/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.IProp
public import Iris.BI
public import Iris.BI.Lib.Fractional
public import Iris.Std.CoPset
public import Iris.Std.Namespaces
public import Iris.Std.GenSetsInstances
public import Iris.Std.HeapInstances
public import Lantana.Prelude.Ids
public import Lantana.Algebra.Measure
public import Lantana.ProgramLogic.TemporalClass
public import Lantana.BaseLogic.Model.OPreds
public import Lantana.BaseLogic.Model.Cut

/-! # The obligation-forest interface

The sealed interface of the obligation model: the predicates (`Par.kids`, `Th.active`,
`Th.carriers`, `Th.done`, `Obl.*`, `Wit.*`, and `Fair.*` for fairness witnesses), the model
updates `|=[n]=>m P` and `|={E₁,E₂}=>m P`, the rounds of a step `mprog` and `mphys`, and their
rules, proved from the model's lemmas through private unfoldings; the last sections give what
adequacy reads of it.
See `docs/model.md`, §7. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (toVal)
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure Ordinals.Ordinal

section Predicates

variable {GF : WorldSig} {Idx : Type} [ModelGS Idx GF]

/-! ## The predicates

Each predicate is an irreducible definition over the model, unfolded only in this file. -/

/-- The children of `p` are exactly `K`. -/
@[irreducible]
def Par.kids (p : Parent) (K : OblIds) : IProp GF := Model.OPreds.parKids p K

/-- Thread `i` is running: the handle by which it terminates. -/
@[irreducible]
def Th.active (i : ThreadId) : IProp GF := Model.OPreds.thActive i

/-- The bill of thread `i`: an upper bound `B` of its children, what a step of `i` pays for. -/
@[irreducible]
def Th.carriers (i : ThreadId) (B : OblIds) : IProp GF := Model.OForest.bill i B

/-- Thread `i` has terminated. -/
@[irreducible]
def Th.done (i : ThreadId) : IProp GF := Model.OPreds.thDone i

/-- Obligation `k` is live (`q` a fraction). -/
@[irreducible]
def Obl.assigned (k : OblId) (q : Qp) : IProp GF := Model.OPreds.oblAssigned k q

/-- Obligation `k` is discharged. -/
@[irreducible]
def Obl.discharged (k : OblId) : IProp GF := Model.OPreds.oblDischarged k

/-- Fuel `μ` of obligation `k` at layer `ℓ`. -/
@[irreducible]
def Obl.fuel (k : OblId) (ℓ : Layer) (μ : Measure) : IProp GF := Model.OPreds.oblFuel k ℓ μ

/-- An invariant over the status of `k`: `P` while live, `R` once discharged. -/
@[irreducible]
def Obl.inv (N : Namespace) (k : OblId) (P R : IProp GF) {r₁ r₂ : GF.I} [HasRank P r₁]
    [HasRank R r₂] : IProp GF :=
  Model.OPreds.oblInv N k P R

/-- A witness of `k` at layer `ℓ`. -/
@[irreducible]
def Wit.layer (k : OblId) (ℓ : Layer) : IProp GF := Model.OPreds.witLayer k ℓ

/-- Witness credits `a` of `k`. -/
@[irreducible]
def Wit.cred (k : OblId) (a : Fuel) : IProp GF := Model.OPreds.witCred k a

/-- The witness induction of `k` at layer `ℓ` with budget `α`, carrying the fuels `F`. -/
@[irreducible]
def Wit.fuels (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) : IProp GF :=
  Model.OPreds.witFuels k ℓ α F

/-- The counts of the family `c`: every `f` with `c f = some e` has been granted exactly `e`
times. -/
@[irreducible]
def Fair.counts (c : FunMap Idx Nat) : IProp GF := Model.OFair.counts c

/-- The count of `f` alone: `f` has been granted exactly `e` times. -/
@[irreducible]
def Fair.count (f : Idx) (e : Nat) : IProp GF := Model.OFair.count f e

/-- The assumption `f` has been granted at least `e` times. -/
@[irreducible]
def Fair.granted (f : Idx) (e : Nat) : IProp GF := Model.OFair.granted f e

/-- `k` is a fairness witness of the assumption `f`, allocated after `e` grants. -/
@[irreducible]
def Fair.wit (k : FairWitId) (f : Idx) (e : Nat) : IProp GF := Model.OFair.wit k f e

/-- Credits `a` of the fairness witness `k`. -/
@[irreducible]
def Fair.cred (k : FairWitId) (a : Fuel) : IProp GF := Model.OFair.cred k a

/-- The induction of the fairness witness `k` with budget `α`, carrying the fuels `F`. -/
@[irreducible]
def Fair.fuels (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) : IProp GF :=
  Model.OFair.fuels k α F

/-! ### Unfolding (private: only this module unfolds the predicates) -/

private theorem Par.kids_unfold : Par.kids (GF := GF) = Model.OPreds.parKids := by
  funext p K; exact Par.kids.eq_1 p K
private theorem Th.active_unfold : Th.active (GF := GF) = Model.OPreds.thActive := by
  funext i; exact Th.active.eq_1 i
private theorem Th.carriers_unfold : Th.carriers (GF := GF) = Model.OForest.bill := by
  funext i B; exact Th.carriers.eq_1 i B
private theorem Th.done_unfold : Th.done (GF := GF) = Model.OPreds.thDone := by
  funext i; exact Th.done.eq_1 i
private theorem Obl.assigned_unfold : Obl.assigned (GF := GF) = Model.OPreds.oblAssigned := by
  funext k q; exact Obl.assigned.eq_1 k q
private theorem Obl.discharged_unfold :
    Obl.discharged (GF := GF) = Model.OPreds.oblDischarged := by
  funext k; exact Obl.discharged.eq_1 k
private theorem Obl.fuel_unfold : Obl.fuel (GF := GF) = Model.OPreds.oblFuel := by
  funext k ℓ μ; exact Obl.fuel.eq_1 k ℓ μ
private theorem Obl.inv_unfold : Obl.inv (GF := GF) = Model.OPreds.oblInv := by
  funext N k P R r₁ r₂ _ _; exact Obl.inv.eq_1 N k P R
private theorem Wit.layer_unfold : Wit.layer (GF := GF) = Model.OPreds.witLayer := by
  funext k ℓ; exact Wit.layer.eq_1 k ℓ
private theorem Wit.cred_unfold : Wit.cred (GF := GF) = Model.OPreds.witCred := by
  funext k a; exact Wit.cred.eq_1 k a
private theorem Wit.fuels_unfold : Wit.fuels (GF := GF) = Model.OPreds.witFuels := by
  funext k ℓ α F; exact Wit.fuels.eq_1 k ℓ α F
private theorem Fair.counts_unfold : Fair.counts (GF := GF) = Model.OFair.counts := by
  funext c; exact Fair.counts.eq_1 c
private theorem Fair.count_unfold : Fair.count (GF := GF) = Model.OFair.count := by
  funext f e; exact Fair.count.eq_1 f e
private theorem Fair.granted_unfold : Fair.granted (GF := GF) = Model.OFair.granted := by
  funext f e; exact Fair.granted.eq_1 f e
private theorem Fair.wit_unfold : Fair.wit (GF := GF) = Model.OFair.wit := by
  funext k f e; exact Fair.wit.eq_1 k f e
private theorem Fair.cred_unfold : Fair.cred (GF := GF) = Model.OFair.cred := by
  funext k a; exact Fair.cred.eq_1 k a
private theorem Fair.fuels_unfold : Fair.fuels (GF := GF) = Model.OFair.fuels := by
  funext k α F; exact Fair.fuels.eq_1 k α F

end Predicates

/-! ## The model updates -/

section Updates

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF]

/-- The base model update `|=[n]=>m P` at position `n`: rounds that may change the obligations
and the witnesses and add fairness witnesses. -/
@[irreducible]
def mupdBase (n : Nat) (P : IProp GF) : IProp GF := Model.mupd n P

/-- The progress round of a step of thread `i` at the moves `mv`, at position `n` and view `tc`,
`crashed`: the obligations of `i` progress, the witnesses get credits and the fairness witnesses
move. -/
@[irreducible]
def mprog (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove) (i : ThreadId)
    (P : IProp GF) : IProp GF :=
  Model.mprog n tc crashed mv i P

/-- The physical round of a step, from position `n₁` and view `tc₁`, `crashed₁` to position `n₂` and
view `tc₂`, `crashed₂`. -/
@[irreducible]
def mphys (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF) : IProp GF :=
  Model.mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P

private theorem mupdBase_unfold : mupdBase (GF := GF) = Model.mupd := by
  funext n P; exact mupdBase.eq_1 n P
private theorem mprog_unfold : mprog (GF := GF) = Model.mprog := by
  funext n tc crashed mv i P; exact mprog.eq_1 n tc crashed mv i P
private theorem mphys_unfold : mphys (GF := GF) = Model.mphys := by
  funext n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P; exact mphys.eq_1 n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P

end Updates

/-! ## Over a cut

The base update and the rounds over the domain cut at `b` (`InvDomain.cut b`) have a rank and
lift to a domain that contains the cut. -/

section Cut

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] {b t : GF.I}

theorem fits_mupdBase_cut (hb : b ≤ t) (n : Nat) {P : IProp GF} (hP : Fits t P) :
    Fits t (letI := InvDomain.cut b; mupdBase n P) := by
  rw [@mupdBase_unfold GF Idx _ (InvDomain.cut b) _]; exact Model.fits_mupd_cut hb n hP

theorem fits_mprog_cut (hb : b ≤ t) (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) (i : ThreadId) {P : IProp GF} (hP : Fits t P) :
    Fits t (letI := InvDomain.cut b; mprog n tc crashed mv i P) := by
  rw [@mprog_unfold GF Idx _ (InvDomain.cut b) _]
  exact Model.fits_mprog_cut hb n tc crashed mv i hP

theorem fits_mphys_cut (hb : b ≤ t) (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    {P : IProp GF} (hP : Fits t P) :
    Fits t (letI := InvDomain.cut b; mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) := by
  rw [@mphys_unfold GF Idx _ (InvDomain.cut b) _]
  exact Model.fits_mphys_cut hb n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ hP

section HasRank

variable {r : GF.I} {P : IProp GF} [HasRank P r] [e : RankEq (Rank.max b r) t]

instance mupdBase_cut_hasRank {n : Nat} : HasRank (letI := InvDomain.cut b; mupdBase n P) t :=
  ⟨fits_mupdBase_cut (e.eq ▸ Rank.le_max_left b r) n
    (HasRank.fits_of_le (e.eq ▸ Rank.le_max_right b r))⟩

instance mprog_cut_hasRank {n tc : Nat} {crashed : ThreadId → Prop} {mv : Idx → CounterMove}
    {i : ThreadId} : HasRank (letI := InvDomain.cut b; mprog n tc crashed mv i P) t :=
  ⟨fits_mprog_cut (e.eq ▸ Rank.le_max_left b r) n tc crashed mv i
    (HasRank.fits_of_le (e.eq ▸ Rank.le_max_right b r))⟩

instance mphys_cut_hasRank {n₁ n₂ tc₁ tc₂ : Nat} {crashed₁ crashed₂ : ThreadId → Prop} :
    HasRank (letI := InvDomain.cut b; mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) t :=
  ⟨fits_mphys_cut (e.eq ▸ Rank.le_max_left b r) n₁ n₂ tc₁ tc₂ crashed₁ crashed₂
    (HasRank.fits_of_le (e.eq ▸ Rank.le_max_right b r))⟩

end HasRank

variable [D : InvDomain GF] (hb : NSet.Subset (NoStepIndex.cut b) D.dom)
include hb

theorem mupdBase_lift_cut (n : Nat) (P : IProp GF) :
    (letI := InvDomain.cut b; mupdBase n P) ⊢ mupdBase n P := by
  rw [@mupdBase_unfold GF Idx _ (InvDomain.cut b) _, @mupdBase_unfold GF Idx _ D _]
  exact Model.mupd_lift_cut hb n P

theorem mprog_lift_cut (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : IProp GF) :
    (letI := InvDomain.cut b; mprog n tc crashed mv i P) ⊢ mprog n tc crashed mv i P := by
  rw [@mprog_unfold GF Idx _ (InvDomain.cut b) _, @mprog_unfold GF Idx _ D _]
  exact Model.mprog_lift_cut hb n tc crashed mv i P

theorem mphys_lift_cut (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (P : IProp GF) :
    (letI := InvDomain.cut b; mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  rw [@mphys_unfold GF Idx _ (InvDomain.cut b) _, @mphys_unfold GF Idx _ D _]
  exact Model.mphys_lift_cut hb n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P

end Cut

/-! ## Notations -/

/-- `|=[n]=>m P`: the base model update; as for `|={E}=> P`, `|=[n]=>m A ∗ B` is
`|=[n]=>m (A ∗ B)`. -/
scoped syntax:max "|=[" term "]=>m " term : term
scoped macro_rules
  | `(|=[$n]=>m $P) => `(mupdBase $n iprop($P))

section
variable {Expr State Event : Type} {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF]
  [ModelGS Idx GF]

/-- The fancy model update `|={E₁,∅}=> |=[n]=>m |={∅,E₂}=> P` at position `n`. -/
def mupdFancy (E₁ E₂ : CoPset) (n : Nat) (P : IProp GF) : IProp GF :=
  iprop(|={E₁,∅}=> |=[n]=>m |={∅,E₂}=> P)

variable [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [TemporalInterp Expr State Event GF]

/-- The model update `|={E₁,E₂}=>m P` of the interface: a fancy update that may also change
the model, keeping the history and temporal interpretations. -/
def mupd (E₁ E₂ : CoPset) (P : IProp GF) : IProp GF :=
  iprop(∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
    historyTInterp h n σ tp -∗ mupdFancy E₁ E₂ n iprop(historyTInterp h n σ tp ∗ P))

end

/-- `|={E₁,E₂}=>m P`: the model update. -/
scoped syntax:max "|={" term "," term "}=>m " term : term
/-- `|={E}=>m P`: the model update at one mask. -/
scoped syntax:max "|={" term "}=>m " term : term
/-- `P ={E₁,E₂}=∗m Q`: the wand form of the model update. -/
scoped syntax:25 term:26 " ={" term "," term "}=∗m " term:25 : term
/-- `P ={E}=∗m Q`. -/
scoped syntax:25 term:26 " ={" term "}=∗m " term:25 : term

scoped macro_rules
  | `(|={$E₁,$E₂}=>m $P) => `(mupd $E₁ $E₂ iprop($P))
  | `(|={$E}=>m $P) => `(mupd $E $E iprop($P))
  | `($P ={$E₁,$E₂}=∗m $Q) => `(iprop($P -∗ |={$E₁,$E₂}=>m $Q))
  | `($P ={$E}=∗m $Q) => `(iprop($P -∗ |={$E}=>m $Q))

/-- `thKids i K`: the children of thread `i` are `K`. -/
scoped notation:max "thKids " i:max K:max => Par.kids (Parent.thread i) K
/-- `oblKids k K`: the children of obligation `k` are `K`. -/
scoped notation:max "oblKids " k:max K:max => Par.kids (Parent.obl k) K
/-- `thActive i`: thread `i` is running. -/
scoped notation:max "thActive " i:max => Th.active i
/-- `thCarriers i B`: the bill of thread `i` is `B`. -/
scoped notation:max "thCarriers " i:max B:max => Th.carriers i B

section Rules

variable {Expr State Event : Type} {GF : WorldSig} {Idx : Type} [ModelGS Idx GF]

/-- The bill of a parent: the bill of a thread, nothing for an obligation. -/
abbrev Par.bill : Parent → OblIds → IProp GF
  | .thread i, B => Th.carriers i B
  | .obl _, _ => iprop(emp)

private theorem Par.bill_unfold : Par.bill (GF := GF) = Model.OForest.parBill := by
  funext p B
  cases p with
  | thread i => exact congrFun (congrFun Th.carriers_unfold i) B
  | obl q => rfl

/-- One unit of fuel at layer `ℓ` is enough to hang below `p`. -/
def Par.below (p : Parent) (ℓ : Layer) : IProp GF :=
  match p with
  | .thread _ => iprop(True)
  | .obl q => iprop(∃ ℓq : Layer, ⌜ℓq < ℓ⌝ ∗ Wit.layer q ℓq)

/-- A new obligation at layer `ℓ` may be created below `p`. -/
def Par.le (p : Parent) (ℓ : Layer) : IProp GF :=
  match p with
  | .thread _ => iprop(True)
  | .obl q => iprop(∃ ℓq : Layer, ⌜ℓq ≤ ℓ⌝ ∗ Wit.layer q ℓq)

/-- `n` units of fuel of each obligation of `K`, at any layers. -/
def Obl.fuels (K : OblIds) (n : Measure) : IProp GF :=
  iprop([∗set] k ∈ K, ∃ ℓ : Layer, Obl.fuel k ℓ n)

/-- The witnesses `R` with their layers. -/
def Wit.layers (R : OblIds) : IProp GF := iprop([∗set] r ∈ R, ∃ ℓ : Layer, Wit.layer r ℓ)

/-- One credit for each witness of `R`, or its discharge (what a step gives back). -/
def Wit.creds (R : OblIds) : IProp GF := iprop([∗set] r ∈ R, Wit.cred r 1 ∨ Obl.discharged r)

/-- What a move gives to the fairness witness `k` of `f`, allocated after `e` grants. -/
@[reducible] def Fair.outcome (k : FairWitId) (f : Idx) (e : Nat) : CounterMove → IProp GF
  | .drop => iprop(Fair.cred k 1 ∨ Fair.granted f (e + 1))
  | .reset => Fair.granted f (e + 1)
  | .stay => iprop(emp)

/-- The fairness witnesses `Rf`. -/
def Fair.witnesses (Rf : FairWitIds) : IProp GF :=
  iprop([∗set] k ∈ Rf, ∃ f e, Fair.wit k f e)

/-- The outcome of the moves `mv` for each fairness witness of `Rf` (what a step gives back). -/
def Fair.outcomes (mv : Idx → CounterMove) (Rf : FairWitIds) : IProp GF :=
  iprop([∗set] k ∈ Rf, ∃ f e, Fair.wit k f e ∗ Fair.outcome k f e (mv f))

/-- The nodes, open and empty, of the threads `< tc` that satisfy `φ`: what the physical round
hands in and out when the crash map changes. -/
abbrev Th.nodes (tc : Nat) (φ : ThreadId → Prop) : IProp GF :=
  iprop([∗list] j ∈ List.range tc, ⌜φ j⌝ -∗ thActive j ∗ thKids j ∅)

private theorem Par.le_unfold (p : Parent) (ℓ : Layer) :
    Par.le (GF := GF) p ℓ = Model.OPreds.parLe p ℓ := by
  cases p with
  | thread j => rfl
  | obl q => unfold Par.le; rw [Wit.layer_unfold]

private theorem Par.below_unfold (p : Parent) (ℓ : Layer) :
    Par.below (GF := GF) p ℓ = Model.OPreds.parBelow p ℓ := by
  cases p with
  | thread j => rfl
  | obl q => unfold Par.below; rw [Wit.layer_unfold]

private theorem Fair.outcome_unfold : Fair.outcome (GF := GF) = Model.OFair.outcome := by
  funext k f e m
  cases m <;> simp only [Fair.outcome, Model.OFair.outcome, Fair.cred_unfold, Fair.granted_unfold]

/-! ## Structural properties -/

instance Par.kids_hasRank (p : Parent) (K : OblIds) :
    HasRank (Par.kids (GF := GF) p K) Rank.zero := by
  rw [Par.kids_unfold]; infer_instance
instance Th.active_hasRank (i : ThreadId) : HasRank (Th.active (GF := GF) i) Rank.zero := by
  rw [Th.active_unfold]; infer_instance
instance Th.carriers_hasRank (i : ThreadId) (B : OblIds) :
    HasRank (Th.carriers (GF := GF) i B) Rank.zero := by
  rw [Th.carriers_unfold]; infer_instance
instance Par.bill_hasRank (p : Parent) (B : OblIds) :
    HasRank (Par.bill (GF := GF) p B) Rank.zero := by
  cases p <;> infer_instance
instance Th.done_hasRank (i : ThreadId) : HasRank (Th.done (GF := GF) i) Rank.zero := by
  rw [Th.done_unfold]; infer_instance
instance Th.done_persistent (i : ThreadId) : Persistent (Th.done (GF := GF) i) := by
  rw [Th.done_unfold]; infer_instance
instance Obl.assigned_hasRank (k : OblId) (q : Qp) :
    HasRank (Obl.assigned (GF := GF) k q) Rank.zero := by
  rw [Obl.assigned_unfold]; infer_instance
instance Obl.assigned_fractional (k : OblId) : Fractional (Obl.assigned (GF := GF) k) := by
  rw [Obl.assigned_unfold]; exact Model.OPreds.oblAssigned_fractional k
instance Obl.discharged_hasRank (k : OblId) :
    HasRank (Obl.discharged (GF := GF) k) Rank.zero := by
  rw [Obl.discharged_unfold]; infer_instance
instance Obl.discharged_persistent (k : OblId) : Persistent (Obl.discharged (GF := GF) k) := by
  rw [Obl.discharged_unfold]; infer_instance
instance Obl.fuel_hasRank (k : OblId) (ℓ : Layer) (μ : Measure) :
    HasRank (Obl.fuel (GF := GF) k ℓ μ) Rank.zero := by
  rw [Obl.fuel_unfold]; infer_instance
instance Obl.inv_persistent (N : Namespace) (k : OblId) (P R : IProp GF) {r₁ r₂ : GF.I}
    [HasRank P r₁] [HasRank R r₂] : Persistent (Obl.inv N k P R) := by
  rw [Obl.inv_unfold]; infer_instance
instance Obl.inv_hasRank (N : Namespace) (k : OblId) (P R : IProp GF) {r₁ r₂ r t : GF.I}
    [HasRank P r₁] [HasRank R r₂] [RankEq (Rank.max r₁ r₂) r] [RankEq (Rank.succ r) t] :
    HasRank (Obl.inv N k P R) t := by
  rw [Obl.inv_unfold]; infer_instance
instance Wit.layer_hasRank (k : OblId) (ℓ : Layer) :
    HasRank (Wit.layer (GF := GF) k ℓ) Rank.zero := by
  rw [Wit.layer_unfold]; infer_instance
instance Wit.layer_persistent (k : OblId) (ℓ : Layer) : Persistent (Wit.layer (GF := GF) k ℓ) := by
  rw [Wit.layer_unfold]; infer_instance
instance Wit.cred_hasRank (k : OblId) (a : Fuel) :
    HasRank (Wit.cred (GF := GF) k a) Rank.zero := by
  rw [Wit.cred_unfold]; infer_instance
instance Wit.fuels_hasRank (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (Wit.fuels (GF := GF) k ℓ α F) Rank.zero := by
  rw [Wit.fuels_unfold]; infer_instance
instance Wit.fuels_empty_persistent (k : OblId) (ℓ : Layer) (α : Fuel) :
    Persistent (Wit.fuels (GF := GF) k ℓ α ∅) := by
  rw [Wit.fuels_unfold]; infer_instance
instance Fair.counts_hasRank (c : FunMap Idx Nat) :
    HasRank (Fair.counts (GF := GF) c) Rank.zero := by
  rw [Fair.counts_unfold]; infer_instance
instance Fair.count_hasRank (f : Idx) (e : Nat) :
    HasRank (Fair.count (GF := GF) f e) Rank.zero := by
  rw [Fair.count_unfold]; infer_instance
instance Fair.granted_hasRank (f : Idx) (e : Nat) :
    HasRank (Fair.granted (GF := GF) f e) Rank.zero := by
  rw [Fair.granted_unfold]; infer_instance
instance Fair.granted_persistent (f : Idx) (e : Nat) :
    Persistent (Fair.granted (GF := GF) f e) := by
  rw [Fair.granted_unfold]; infer_instance
instance Fair.wit_hasRank (k : FairWitId) (f : Idx) (e : Nat) :
    HasRank (Fair.wit (GF := GF) k f e) Rank.zero := by
  rw [Fair.wit_unfold]; infer_instance
instance Fair.wit_persistent (k : FairWitId) (f : Idx) (e : Nat) :
    Persistent (Fair.wit (GF := GF) k f e) := by
  rw [Fair.wit_unfold]; infer_instance
instance Fair.cred_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (Fair.cred (GF := GF) k a) Rank.zero := by
  rw [Fair.cred_unfold]; infer_instance
instance Fair.fuels_hasRank (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (Fair.fuels (GF := GF) k α F) Rank.zero := by
  rw [Fair.fuels_unfold]; infer_instance
instance Fair.outcome_hasRank (k : FairWitId) (f : Idx) (e : Nat) (m : CounterMove) :
    HasRank (Fair.outcome (GF := GF) k f e m) Rank.zero := by
  cases m <;> infer_instance
instance Fair.witnesses_persistent (Rf : FairWitIds) :
    Persistent (Fair.witnesses (GF := GF) Rf) := by
  unfold Fair.witnesses; infer_instance
instance Par.below_hasRank (p : Parent) (ℓ : Layer) :
    HasRank (Par.below (GF := GF) p ℓ) Rank.zero := by
  cases p <;> (unfold Par.below; infer_instance)
instance Par.le_hasRank (p : Parent) (ℓ : Layer) :
    HasRank (Par.le (GF := GF) p ℓ) Rank.zero := by
  cases p <;> (unfold Par.le; infer_instance)
instance Obl.fuels_hasRank (K : OblIds) (n : Measure) :
    HasRank (Obl.fuels (GF := GF) K n) Rank.zero := by
  unfold Obl.fuels; infer_instance
instance Wit.layers_hasRank (R : OblIds) : HasRank (Wit.layers (GF := GF) R) Rank.zero := by
  unfold Wit.layers; infer_instance
instance Wit.creds_hasRank (R : OblIds) : HasRank (Wit.creds (GF := GF) R) Rank.zero := by
  unfold Wit.creds; infer_instance
instance Fair.witnesses_hasRank (Rf : FairWitIds) :
    HasRank (Fair.witnesses (GF := GF) Rf) Rank.zero := by
  unfold Fair.witnesses; infer_instance
instance Fair.outcomes_hasRank (mv : Idx → CounterMove) (Rf : FairWitIds) :
    HasRank (Fair.outcomes (GF := GF) mv Rf) Rank.zero := by
  unfold Fair.outcomes; infer_instance

/-! ## The base model update and the rounds of a step

Their structural rules, used by the program logic to prove the rules of `lWP`. -/

section Base
variable [InvGS GF] [InvDomain GF]

theorem mupdBase_intro (n : Nat) (P : IProp GF) : P ⊢ |=[n]=>m P := by
  rw [mupdBase_unfold]; exact Model.mupd_intro n P

/-- A fancy update at the empty mask can be absorbed by the base model update. -/
theorem fupd_mupdBase_elim (n : Nat) (P : IProp GF) :
    (|={∅}=> |=[n]=>m P) ⊢ |=[n]=>m P := by
  rw [mupdBase_unfold]; exact Model.fupd_mupd_elim n P

theorem mupdBase_bind (n : Nat) (P Q : IProp GF) :
    (P -∗ |=[n]=>m Q) ⊢ (|=[n]=>m P) -∗ |=[n]=>m Q := by
  rw [mupdBase_unfold]; exact Model.mupd_bind n P Q

theorem mprog_wand (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P Q : IProp GF) :
    (P -∗ Q) ⊢ mprog n tc crashed mv i P -∗ mprog n tc crashed mv i Q := by
  rw [mprog_unfold]; exact Model.mprog_wand n tc crashed mv i P Q

theorem mphys_wand (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P Q : IProp GF) :
    (P -∗ Q) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P -∗ mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ Q := by
  rw [mphys_unfold]; exact Model.mphys_wand n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P Q

/-- A fancy update at the empty mask before the progress round is absorbed. -/
theorem fupd_mprog (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : IProp GF) :
    (|={∅}=> mprog n tc crashed mv i P) ⊢ mprog n tc crashed mv i P := by
  rw [mprog_unfold]; exact Model.fupd_mprog n tc crashed mv i P

/-- A fancy update at the empty mask before the physical round is absorbed. -/
theorem fupd_mphys (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF) :
    (|={∅}=> mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  rw [mphys_unfold]; exact Model.fupd_mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P

end Base

/-! ## The model update: the three core rules (the rest is derived) -/

section ModelUpdate
variable [InvGS GF] [InvDomain GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF]
  [TemporalInterp Expr State Event GF]

theorem fupd_mupd (E₁ E₂ : CoPset) (P : IProp GF) :
    (|={E₁,E₂}=> P) ⊢ mupd (Expr := Expr) (State := State) E₁ E₂ P := by
  unfold mupd mupdFancy
  iintro HP %h %n %σ %tp HT
  imod HP with HP
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iapply mupdBase_intro
  imod Hclose with -
  imodintro
  iframe HT HP

theorem mupd_bind (E₁ E₂ E₃ : CoPset) (P Q : IProp GF) :
    (P -∗ mupd (Expr := Expr) (State := State) E₂ E₃ Q) ⊢
      mupd (Expr := Expr) (State := State) E₁ E₂ P -∗
        mupd (Expr := Expr) (State := State) E₁ E₃ Q := by
  unfold mupd mupdFancy
  iintro HPQ HP %h %n %σ %tp HT
  imod HP $$ %h %n %σ %tp HT with HP
  imodintro
  iapply mupdBase_bind n _ _ $$ [HPQ] HP
  iintro HP
  iapply fupd_mupdBase_elim
  imod HP with ⟨HT, HP⟩
  iapply HPQ $$ HP %h %n %σ %tp HT

/-- A base model update at every position is a model update at one mask: how the forest
operations are lifted from their base forms. -/
private theorem mupd_of_base (E : CoPset) (P : IProp GF) :
    (∀ n, |=[n]=>m P) ⊢ mupd (Expr := Expr) (State := State) E E P := by
  unfold mupd mupdFancy
  iintro H %h %n %σ %tp HT
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  ihave H := H $$ %n
  iapply mupdBase_bind n P _ $$ [Hclose HT] H
  iintro HP
  iapply mupdBase_intro
  imod Hclose with -
  imodintro
  iframe HT HP

end ModelUpdate

/-! ## Logical rules -/

theorem Obl.assigned_discharged_false (k : OblId) (q : Qp) :
    Obl.assigned (GF := GF) k q ⊢ Obl.discharged k -∗ False := by
  rw [Obl.assigned_unfold, Obl.discharged_unfold]
  exact Model.OPreds.oblAssigned_discharged_false k q

theorem Obl.kids_discharged_false (k : OblId) (K : OblIds) :
    oblKids k K ⊢ Obl.discharged (GF := GF) k -∗ False := by
  rw [Par.kids_unfold, Obl.discharged_unfold]
  exact Model.OPreds.oblKids_discharged_false k K

theorem Par.kids_discharged (k : OblId) (p : Parent) (K : OblIds) :
    Par.kids (GF := GF) p K ⊢ Obl.discharged k -∗ ⌜k ∉ K⌝ := by
  rw [Par.kids_unfold, Obl.discharged_unfold]
  exact Model.OPreds.parKids_discharged k p K

/-- The children predicate of a parent is exclusive. -/
theorem Par.kids_excl (p : Parent) (K₁ K₂ : OblIds) :
    Par.kids (GF := GF) p K₁ ⊢ Par.kids p K₂ -∗ False := by
  rw [Par.kids_unfold]
  iintro H₁ H₂
  icases (Model.OPreds.parKids_unfold p K₁).1 $$ H₁ with ⟨-, H₁, -⟩
  icases (Model.OPreds.parKids_unfold p K₂).1 $$ H₂ with ⟨-, H₂, -⟩
  iapply Model.OForest.kids_excl p K₁ K₂ $$ [$H₁ $H₂]

theorem Th.active_done_false (i : ThreadId) : Th.active (GF := GF) i ⊢ Th.done i -∗ False := by
  rw [Th.active_unfold, Th.done_unfold]
  exact Model.OPreds.thActive_done_false i

/-- Fuels at one layer with equal interpretations are equal. -/
theorem Obl.fuel_eq_of_rep (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ = Measure.rep ℓ μ₂) :
    Obl.fuel (GF := GF) k ℓ μ₁ ⊣⊢ Obl.fuel k ℓ μ₂ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_eq_of_rep k ℓ h

section BUpd

theorem Obl.fuel_mono_gen (k : OblId) {ℓ₁ ℓ₂ : Layer} {μ₁ μ₂ : Measure} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : Measure.rep ℓ₁ μ₁ ≤ Measure.rep ℓ₂ μ₂) :
    Obl.fuel (GF := GF) k ℓ₂ μ₂ ⊢ |==> Obl.fuel k ℓ₁ μ₁ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_mono_gen k hℓ h

theorem Obl.fuel_extend (k : OblId) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ₂ 1 ⊢ |==> Obl.fuel k ℓ₁ μ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_extend k h μ

theorem Wit.cred_mono (k : OblId) {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    Wit.cred (GF := GF) k a₁ ⊢ |==> Wit.cred k a₀ := by
  rw [Wit.cred_unfold]; exact Model.OPreds.witCred_mono k h

end BUpd

theorem Obl.fuel_add (k : OblId) (ℓ : Layer) (μ₁ μ₂ : Measure) :
    Obl.fuel (GF := GF) k ℓ (μ₁ + μ₂) ⊣⊢ Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ μ₂ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_add k ℓ μ₁ μ₂

theorem Wit.cred_split (k : OblId) (a₀ a₁ : Fuel) :
    Wit.cred (GF := GF) k (a₀ +ₕ a₁) ⊣⊢ Wit.cred k a₀ ∗ Wit.cred k a₁ := by
  rw [Wit.cred_unfold]; exact Model.OPreds.witCred_split k a₀ a₁

/-! ## Invariants over obligations -/

section FUpd
variable [InvGS GF] [D : InvDomain GF]

theorem Obl.inv_alloc_assigned (E : CoPset) (N : Namespace) (k : OblId) (P R : IProp GF)
    {r₁ r₂ r : GF.I} [HasRank P r₁] [HasRank R r₂] [RankEq (Rank.max r₁ r₂) r]
    [InDomain GF r] :
    ⊢@{IProp GF} Obl.assigned k (Qp.half 1) -∗ P ={E}=∗ Obl.inv N k P R := by
  rw [Obl.assigned_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_alloc_assigned E N k P R

theorem Obl.inv_alloc_discharged (E : CoPset) (N : Namespace) (k : OblId) (P R : IProp GF)
    {r₁ r₂ r : GF.I} [HasRank P r₁] [HasRank R r₂] [RankEq (Rank.max r₁ r₂) r]
    [InDomain GF r] :
    ⊢@{IProp GF} Obl.discharged k -∗ R ={E}=∗ Obl.inv N k P R := by
  rw [Obl.discharged_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_alloc_discharged E N k P R

/-- The content of an obligation invariant: `P` with half of the assignment while live, `R`
with the discharge once discharged. -/
def Obl.variant (k : OblId) (P R : IProp GF) : IProp GF :=
  iprop((Obl.assigned k (Qp.half 1) ∗ P) ∨ (Obl.discharged k ∗ R))

theorem Obl.inv_acc (E : CoPset) (N : Namespace) (k : OblId) (P R : IProp GF)
    {r₁ r₂ r : GF.I} [HasRank P r₁] [HasRank R r₂] [RankEq (Rank.max r₁ r₂) r]
    [InDomain GF r] (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ |={E, E \ ↑N}=> Obl.variant k P R ∗
      (Obl.variant k P R ={E \ ↑N, E}=∗ True) := by
  unfold Obl.variant
  rw [Obl.assigned_unfold, Obl.discharged_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_acc E N k P R hN

end FUpd

/-! ## Witness induction -/

section WitnessInduction

theorem Wit.fuels_init (k : OblId) (ℓ : Layer) :
    Wit.layer (GF := GF) k ℓ ⊢ ∃ α : Fuel, Wit.fuels k ℓ α ∅ := by
  rw [Wit.layer_unfold, Wit.fuels_unfold]; exact Model.OPreds.witFuels_init k ℓ

/-- The layer of a package of collected fuels; it is persistent, so the package is kept. -/
theorem Wit.fuels_layer (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Wit.fuels (GF := GF) k ℓ α F ⊢ Wit.layer k ℓ := by
  rw [Wit.fuels_unfold, Wit.layer_unfold]
  exact Model.OPreds.witFuels_layer k ℓ α F

/-- Collecting the fuel of `f`; an entry that `F` already has for `f` is replaced, and the fuel
collected for it is dropped. -/
theorem Wit.fuels_add (k : OblId) {ℓ₁ ℓ₂ : Layer} (α : Fuel) (F : OblMap (Layer × Measure))
    (f : OblId) (μ : Measure) (h : ℓ₁ < ℓ₂) :
    Wit.fuels (GF := GF) k ℓ₁ α F ⊢ Obl.fuel f ℓ₂ (μ * ▽) ==∗
      Wit.fuels k ℓ₁ α (F.insert f (ℓ₂, μ)) := by
  rw [Wit.fuels_unfold, Obl.fuel_unfold, OblMap.insert_eq]
  exact Model.OPreds.witFuels_add k α F f μ h

theorem Wit.fuels_decr (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Wit.fuels (GF := GF) k ℓ α F ⊢ Wit.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Wit.fuels k ℓ α₀ F ∗
        [∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 lm.2 := by
  rw [Wit.fuels_unfold, Wit.cred_unfold, Obl.fuel_unfold]
  exact Model.OPreds.witFuels_decr k ℓ α F

end WitnessInduction

/-! ## Fairness witnesses -/

theorem Fair.granted_mono {f : Idx} {e e' : Nat} (h : e' ≤ e) :
    Fair.granted f e ⊢@{IProp GF} Fair.granted f e' := by
  rw [Fair.granted_unfold]; exact Model.OFair.granted_mono h

theorem Fair.granted_zero (f : Idx) : ⊢@{IProp GF} |==> Fair.granted f 0 := by
  rw [Fair.granted_unfold]; exact Model.OFair.granted_zero f

theorem Fair.count_granted (f : Idx) (e : Nat) : Fair.count f e ⊢@{IProp GF} Fair.granted f e := by
  rw [Fair.count_unfold, Fair.granted_unfold]; exact Model.OFair.count_granted f e

theorem Fair.count_granted_le (f : Idx) (e e' : Nat) :
    Fair.count f e ∗ Fair.granted f e' ⊢@{IProp GF} ⌜e' ≤ e⌝ := by
  rw [Fair.count_unfold, Fair.granted_unfold]; exact Model.OFair.count_granted_le f e e'

/-- The count of `f` contradicts more grants of `f`. -/
theorem Fair.count_granted_false {f : Idx} {e e' : Nat} (h : e < e') :
    Fair.count f e ∗ Fair.granted f e' ⊢@{IProp GF} False :=
  (Fair.count_granted_le f e e').trans (BI.pure_elim' fun hle => absurd h (Nat.not_lt.mpr hle))

theorem Fair.counts_granted {c : FunMap Idx Nat} {f : Idx} {e : Nat} (h : c f = some e) :
    Fair.counts c ⊢@{IProp GF} Fair.granted f e := by
  rw [Fair.counts_unfold, Fair.granted_unfold]; exact Model.OFair.counts_granted h

theorem Fair.counts_granted_le {c : FunMap Idx Nat} {f : Idx} {e e' : Nat}
    (h : c f = some e) : Fair.counts c ∗ Fair.granted f e' ⊢@{IProp GF} ⌜e' ≤ e⌝ := by
  rw [Fair.counts_unfold, Fair.granted_unfold]; exact Model.OFair.counts_granted_le h

theorem Fair.counts_granted_false {c : FunMap Idx Nat} {f : Idx} {e e' : Nat}
    (h : c f = some e) (he : e < e') : Fair.counts c ∗ Fair.granted f e' ⊢@{IProp GF} False :=
  (Fair.counts_granted_le h).trans (BI.pure_elim' fun hle => absurd he (Nat.not_lt.mpr hle))

/-- `Fair.counts` splits along families with disjoint domains. -/
theorem Fair.counts_union {c₁ c₂ : FunMap Idx Nat} (h : ∀ f, c₁ f = none ∨ c₂ f = none) :
    Fair.counts (fun f => (c₁ f).or (c₂ f)) ⊣⊢@{IProp GF} Fair.counts c₁ ∗ Fair.counts c₂ := by
  rw [Fair.counts_unfold]; exact Model.OFair.counts_union h

theorem Fair.counts_none : ⊢@{IProp GF} |==> Fair.counts fun (_ : Idx) => none := by
  rw [Fair.counts_unfold]; exact Model.OFair.counts_none

theorem Fair.counts_congr {c c' : FunMap Idx Nat} (h : ∀ f, c f = c' f) :
    Fair.counts c ⊢@{IProp GF} Fair.counts c' := by
  rw [funext h]

open Iris.Std in
/-- The count of `f` out of a bundle that has it. -/
theorem Fair.counts_delete [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = some e) : Fair.counts c ⊣⊢@{IProp GF} Fair.count f e ∗ Fair.counts (delete c f) := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_delete h

open Iris.Std in
/-- The count of `f` into a bundle that does not have it. -/
theorem Fair.counts_insert [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = none) : Fair.counts (insert c f e) ⊣⊢@{IProp GF} Fair.count f e ∗ Fair.counts c := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_insert h

open Iris.Std in
/-- The count of `f` alone is the bundle with `f` alone. -/
theorem Fair.counts_singleton [DecidableEq Idx] (f : Idx) (e : Nat) :
    Fair.counts (insert ∅ f e) ⊣⊢@{IProp GF} Fair.count f e := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_singleton f e

theorem Fair.wit_granted (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit k f e ⊢@{IProp GF} Fair.granted f e := by
  rw [Fair.wit_unfold, Fair.granted_unfold]; exact Model.OFair.wit_granted k f e

theorem Fair.wit_agree (k : FairWitId) (f f' : Idx) (e e' : Nat) :
    Fair.wit k f e ⊢@{IProp GF} Fair.wit k f' e' -∗ ⌜f = f' ∧ e = e'⌝ := by
  rw [Fair.wit_unfold]; exact Model.OFair.wit_agree k f f' e e'

theorem Fair.wit_count_le (k : FairWitId) (f : Idx) (e e' : Nat) :
    Fair.wit k f e ∗ Fair.count f e' ⊢@{IProp GF} ⌜e ≤ e'⌝ := by
  rw [Fair.wit_unfold, Fair.count_unfold]; exact Model.OFair.wit_count_le k f e e'

theorem Fair.wit_counts_le {c : FunMap Idx Nat} {k : FairWitId} {f : Idx} {e e' : Nat}
    (h : c f = some e') : Fair.wit k f e ∗ Fair.counts c ⊢@{IProp GF} ⌜e ≤ e'⌝ := by
  rw [Fair.wit_unfold, Fair.counts_unfold]; exact Model.OFair.wit_counts_le h

/-- The empty induction package of a fairness witness. -/
theorem Fair.fuels_init (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit (GF := GF) k f e ⊢ ∃ α : Fuel, Fair.fuels k α ∅ := by
  rw [Fair.wit_unfold, Fair.fuels_unfold]; exact Model.OFair.fuels_init k f e

/-- Collecting the fuel of `g` at any layer; an entry that `F` already has for `g` is replaced,
and the fuel collected for it is dropped. -/
theorem Fair.fuels_add (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) (g : OblId)
    (ℓ : Layer) (μ : Measure) :
    Fair.fuels (GF := GF) k α F ⊢ Obl.fuel g ℓ (μ * ▽) ==∗ Fair.fuels k α (F.insert g (ℓ, μ)) := by
  rw [Fair.fuels_unfold, Obl.fuel_unfold, OblMap.insert_eq]
  exact Model.OFair.fuels_add k α F g ℓ μ

theorem Fair.fuels_decr (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Fair.fuels (GF := GF) k α F ⊢ Fair.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Fair.fuels k α₀ F ∗
        [∗map] g ↦ lm ∈ F, Obl.fuel g lm.1 lm.2 := by
  rw [Fair.fuels_unfold, Fair.cred_unfold, Obl.fuel_unfold]
  exact Model.OFair.fuels_decr k α F

/-! ## Model updates that keep every obligation live

Each operation of this section and the next two is stated as a base model update at every
position `n` (`…_mupdBase`), which runs where only the state interpretation is at hand
(`lwp_stateInterp_mupd`), and as a model update derived from it. -/

section ForestOperations
variable [InvGS GF] [InvDomain GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF]
  [TemporalInterp Expr State Event GF]

/-- `Th.terminate` as a base model update. -/
theorem Th.terminate_mupdBase (n : Nat) (i : ThreadId) :
    Th.active (GF := GF) i ⊢ thKids i ∅ -∗ |=[n]=>m Th.done i := by
  rw [Th.active_unfold, Par.kids_unfold, Th.done_unfold, mupdBase_unfold]
  exact Model.OPreds.thread_terminate_mupd n i

/-- A thread without children trades its active handle for `Th.done i`. -/
theorem Th.terminate (E : CoPset) (i : ThreadId) :
    Th.active (GF := GF) i ⊢ thKids i ∅ -∗ |={E}=>m Th.done i := by
  iintro Ha H
  iapply mupd_of_base
  iintro %n
  iapply Th.terminate_mupdBase n i $$ Ha H

/-- `Obl.new` as a base model update. -/
theorem Obl.new_mupdBase (n : Nat) (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (GF := GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |=[n]=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ := by
  rw [Par.kids_unfold, Par.bill_unfold, Obl.assigned_unfold, Obl.fuel_unfold, Wit.layer_unfold,
    Par.le_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_new_mupd n p K B ℓ μ

/-- A new obligation below `p`, at layer `ℓ` with fuel `μ`, added to the children and the bill of
`p`. -/
theorem Obl.new (E : CoPset) (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (GF := GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ := by
  iintro Hb Hp HB
  iapply mupd_of_base
  iintro %n
  iapply Obl.new_mupdBase n p K B ℓ μ $$ Hb Hp HB

/-- `Obl.new_discharged` as a base model update. -/
theorem Obl.new_discharged_mupdBase (n : Nat) (ℓ : Layer) :
    ⊢ |=[n]=>m ∃ k : OblId, Obl.discharged (GF := GF) k ∗ Wit.layer k ℓ := by
  rw [Obl.discharged_unfold, Wit.layer_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_new_discharged_mupd n ℓ

/-- A new obligation, already discharged, with its witness at layer `ℓ`. -/
theorem Obl.new_discharged (E : CoPset) (ℓ : Layer) :
    ⊢ |={E}=>m ∃ k : OblId, Obl.discharged (GF := GF) k ∗ Wit.layer k ℓ := by
  iapply mupd_of_base
  iintro %n
  iapply Obl.new_discharged_mupdBase n ℓ

/-- `Obl.move` as a base model update. -/
theorem Obl.move_mupdBase (n : Nat) (p₁ p₂ : Parent) (K₁ K₂ B₂ : OblIds) (k : OblId) (ℓ : Layer)
    (hk : k ∈ K₁) :
    Par.below (GF := GF) p₂ ℓ ⊢ Par.kids p₁ K₁ -∗ Par.kids p₂ K₂ -∗ Par.bill p₂ B₂ -∗
      Obl.fuel k ℓ 1 -∗ |=[n]=>m ⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗
        Par.kids p₂ (K₂.insert k) ∗ Par.bill p₂ (B₂.insert k) := by
  rw [Par.kids_unfold, Par.bill_unfold, Obl.fuel_unfold, Par.below_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_move_mupd n p₁ p₂ K₁ K₂ B₂ k ℓ hk

/-- With one unit of its fuel at layer `ℓ`, a child `k` of `p₁` moves to the children and the bill
of `p₂`. -/
theorem Obl.move (E : CoPset) (p₁ p₂ : Parent) (K₁ K₂ B₂ : OblIds) (k : OblId) (ℓ : Layer)
    (hk : k ∈ K₁) :
    Par.below (GF := GF) p₂ ℓ ⊢ Par.kids p₁ K₁ -∗ Par.kids p₂ K₂ -∗ Par.bill p₂ B₂ -∗
      Obl.fuel k ℓ 1 -∗ |={E}=>m ⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗
        Par.kids p₂ (K₂.insert k) ∗ Par.bill p₂ (B₂.insert k) := by
  iintro Hb H₁ H₂ HB Hf
  iapply mupd_of_base
  iintro %n
  iapply Obl.move_mupdBase n p₁ p₂ K₁ K₂ B₂ k ℓ hk $$ Hb H₁ H₂ HB Hf

/-- `Obl.move_up` as a base model update. -/
theorem Obl.move_up_mupdBase (n : Nat) (p : Parent) (K B : OblIds) (k : OblId) (Kk : OblIds)
    (x : OblId) (hk : k ∈ K) (hx : x ∈ Kk) :
    Par.kids (GF := GF) p K ⊢ Par.bill p B -∗ oblKids k Kk -∗
      |=[n]=>m ⌜x ∉ K⌝ ∗ Par.kids p (K.insert x) ∗ Par.bill p (B.insert x) ∗
        oblKids k (Kk.erase x) := by
  rw [Par.kids_unfold, Par.bill_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_move_up_mupd n p K B k Kk x hk hx

/-- A child `x` of the child `k` of `p` moves up to the children and the bill of `p`. -/
theorem Obl.move_up (E : CoPset) (p : Parent) (K B : OblIds) (k : OblId) (Kk : OblIds) (x : OblId)
    (hk : k ∈ K) (hx : x ∈ Kk) :
    Par.kids (GF := GF) p K ⊢ Par.bill p B -∗ oblKids k Kk -∗
      |={E}=>m ⌜x ∉ K⌝ ∗ Par.kids p (K.insert x) ∗ Par.bill p (B.insert x) ∗
        oblKids k (Kk.erase x) := by
  iintro Hp HB Hk
  iapply mupd_of_base
  iintro %n
  iapply Obl.move_up_mupdBase n p K B k Kk x hk hx $$ Hp HB Hk

/-- `Fair.wit_alloc` as a base model update. -/
theorem Fair.wit_alloc_mupdBase (n : Nat) (f : Idx) (e' : Nat) :
    Fair.granted (GF := GF) f e' ⊢ |=[n]=>m ∃ k e, ⌜e' ≤ e⌝ ∗ Fair.wit k f e := by
  rw [Fair.granted_unfold, Fair.wit_unfold, mupdBase_unfold]
  exact Model.OPreds.fair_alloc_mupd n f e'

/-- A new fairness witness of `f`, allocated after at least `e'` grants. -/
theorem Fair.wit_alloc (E : CoPset) (f : Idx) (e' : Nat) :
    Fair.granted (GF := GF) f e' ⊢ |={E}=>m ∃ k e, ⌜e' ≤ e⌝ ∗ Fair.wit k f e := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Fair.wit_alloc_mupdBase n f e' $$ H

/-! ## The bill of a thread -/

/-- `Th.carriers_kids_subset` as a base model update. -/
theorem Th.carriers_kids_subset_mupdBase (n : Nat) (i : ThreadId) (B K : OblIds) :
    Th.carriers (GF := GF) i B ⊢ thKids i K -∗ |=[n]=>m ⌜K ⊆ B⌝ ∗ thCarriers i B ∗ thKids i K := by
  rw [Th.carriers_unfold, Par.kids_unfold, mupdBase_unfold]
  exact Model.OPreds.bill_kids_subset_mupd n i B K

/-- The bill of thread `i` contains its children. -/
theorem Th.carriers_kids_subset (E : CoPset) (i : ThreadId) (B K : OblIds) :
    Th.carriers (GF := GF) i B ⊢ thKids i K -∗ |={E}=>m ⌜K ⊆ B⌝ ∗ thCarriers i B ∗ thKids i K := by
  iintro Hb Hk
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_kids_subset_mupdBase n i B K $$ Hb Hk

/-- `Th.carriers_resync` as a base model update. -/
theorem Th.carriers_resync_mupdBase (n : Nat) (i : ThreadId) (B K : OblIds) :
    Th.carriers (GF := GF) i B ⊢ thKids i K -∗ |=[n]=>m thCarriers i K ∗ thKids i K := by
  rw [Th.carriers_unfold, Par.kids_unfold, mupdBase_unfold]
  exact Model.OPreds.bill_resync_mupd n i B K

/-- The bill of thread `i` becomes its children. -/
theorem Th.carriers_resync (E : CoPset) (i : ThreadId) (B K : OblIds) :
    Th.carriers (GF := GF) i B ⊢ thKids i K -∗ |={E}=>m thCarriers i K ∗ thKids i K := by
  iintro Hb Hk
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_resync_mupdBase n i B K $$ Hb Hk

/-- `Th.carriers_erase_discharged` as a base model update. -/
theorem Th.carriers_erase_discharged_mupdBase (n : Nat) (i : ThreadId) (B : OblIds) (k : OblId) :
    Th.carriers (GF := GF) i B ⊢ Obl.discharged k -∗ |=[n]=>m thCarriers i (B.erase k) := by
  rw [Th.carriers_unfold, Obl.discharged_unfold, mupdBase_unfold]
  exact Model.OPreds.bill_erase_discharged_mupd n i B k

/-- A discharged obligation leaves the bill of thread `i`. -/
theorem Th.carriers_erase_discharged (E : CoPset) (i : ThreadId) (B : OblIds) (k : OblId) :
    Th.carriers (GF := GF) i B ⊢ Obl.discharged k -∗ |={E}=>m thCarriers i (B.erase k) := by
  iintro Hb Hd
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_erase_discharged_mupdBase n i B k $$ Hb Hd

/-- `Obl.check_witness` as a base model update. -/
theorem Obl.check_witness_mupdBase (n : Nat) (r : OblId) (ℓ : Layer) :
    Wit.layer (GF := GF) r ℓ ⊢ |=[n]=>m (Wit.cred r 0 ∨ Obl.discharged r) := by
  rw [Wit.layer_unfold, Wit.cred_unfold, Obl.discharged_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_check_witness_mupd n r ℓ

/-- The witness of `r` gets zero credits, or `r` is discharged. -/
theorem Obl.check_witness (E : CoPset) (r : OblId) (ℓ : Layer) :
    Wit.layer (GF := GF) r ℓ ⊢ |={E}=>m (Wit.cred r 0 ∨ Obl.discharged r) := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Obl.check_witness_mupdBase n r ℓ $$ H

/-! ## Discharge -/

/-- `Obl.discharge_leaf` as a base model update. -/
theorem Obl.discharge_leaf_mupdBase (n : Nat) (p : Parent) (K : OblIds) (k : OblId) (hk : k ∈ K) :
    Par.kids (GF := GF) p K ⊢ oblKids k ∅ -∗ Obl.assigned k 1 -∗
      |=[n]=>m Par.kids p (K.erase k) ∗ Obl.discharged k := by
  rw [Par.kids_unfold, Obl.assigned_unfold, Obl.discharged_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_discharge_mupd n p K k hk

/-- A leaf `k` below `p`, with its whole assignment, is discharged and leaves the children of
`p`. -/
theorem Obl.discharge_leaf (E : CoPset) (p : Parent) (K : OblIds) (k : OblId) (hk : k ∈ K) :
    Par.kids (GF := GF) p K ⊢ oblKids k ∅ -∗ Obl.assigned k 1 -∗
      |={E}=>m Par.kids p (K.erase k) ∗ Obl.discharged k := by
  iintro Hp Hk Ha
  iapply mupd_of_base
  iintro %n
  iapply Obl.discharge_leaf_mupdBase n p K k hk $$ Hp Hk Ha

/-- `Obl.kids_rank` as a base model update. -/
theorem Obl.kids_rank_mupdBase (n : Nat) (S : OblIds) (kids : OblId → OblIds) :
    ([∗set] k ∈ S, (oblKids k (kids k) : IProp GF)) ⊢ |=[n]=>m
      ⌜∃ r : OblId → Fuel, ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x⌝ ∗
      [∗set] k ∈ S, oblKids k (kids k) := by
  rw [Par.kids_unfold, mupdBase_unfold]
  exact Model.OPreds.kids_rank_mupd n S kids

/-- A rank of the obligations of `S` that grows from parent to child. -/
theorem Obl.kids_rank (E : CoPset) (S : OblIds) (kids : OblId → OblIds) :
    ([∗set] k ∈ S, (oblKids k (kids k) : IProp GF)) ⊢ |={E}=>m
      ⌜∃ r : OblId → Fuel, ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x⌝ ∗
      [∗set] k ∈ S, oblKids k (kids k) := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Obl.kids_rank_mupdBase n S kids $$ H

end ForestOperations

/-! ## Physical steps -/

section Physical
variable [InvGS GF] [InvDomain GF]

/-- A step of thread `i` at the moves `mv` burns one unit of fuel of each obligation of the bill
of `i`, gives one credit for each live witness in `R`, counts the grants among the counts `c`
handed in, and gives each fairness witness of `Rf` its outcome. -/
theorem step_progress (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (B R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat) (P : IProp GF)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    thCarriers i B ⊢ Obl.fuels B 1 -∗ Wit.layers R -∗ Fair.counts c -∗ Fair.witnesses Rf -∗
      (thCarriers i B -∗ Wit.creds R -∗
        Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗ Fair.outcomes mv Rf ={∅}=∗ P) -∗
      mprog n tc crashed mv i P := by
  unfold Obl.fuels Wit.layers Wit.creds Fair.witnesses Fair.outcomes
  rw [Th.carriers_unfold, Obl.fuel_unfold, Wit.layer_unfold, Wit.cred_unfold,
    Obl.discharged_unfold, Fair.counts_unfold, Fair.wit_unfold, Fair.outcome_unfold, mprog_unfold]
  exact Model.OPreds.mprog_step_bill n tc crashed mv i B R Rf c P hc

/-- A crashed thread steps for free, but for the counts of the assumptions it grants. -/
theorem step_progress_crashed (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    {i : ThreadId} (hcr : crashed i) (B R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat)
    (P : IProp GF) (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    thCarriers i B ⊢ Wit.layers R -∗ Fair.counts c -∗ Fair.witnesses Rf -∗
      (thCarriers i ∅ -∗ Wit.creds R -∗
        Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗ Fair.outcomes mv Rf ={∅}=∗ P) -∗
      mprog n tc crashed mv i P := by
  unfold Wit.layers Wit.creds Fair.witnesses Fair.outcomes
  rw [Th.carriers_unfold, Wit.layer_unfold, Wit.cred_unfold, Obl.discharged_unfold,
    Fair.counts_unfold, Fair.wit_unfold, Fair.outcome_unfold, mprog_unfold]
  exact Model.OPreds.mprog_step_crashed n tc crashed mv hcr B R Rf c P hc

/-- `step_progress` for a step that grants no assumption, without counts and fairness
witnesses. -/
theorem step_progress_ungranted (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) (i : ThreadId) (B R : OblIds) (P : IProp GF)
    (hmv : GrantsOnly (fun _ => False) mv) :
    thCarriers i B ⊢ Obl.fuels B 1 -∗ Wit.layers R -∗
      (thCarriers i B -∗ Wit.creds R ={∅}=∗ P) -∗ mprog n tc crashed mv i P := by
  iintro HB HF HR H
  iapply fupd_mprog
  imod Fair.counts_none (GF := GF) (Idx := Idx) with Hc
  imodintro
  iapply step_progress n tc crashed mv i B R ∅ (fun _ => none) P (hmv.mono fun _ => False.elim)
    $$ HB HF HR Hc [] [H]
  · iunfold Fair.witnesses
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  · iintro HB HC - -
    iapply H $$ HB HC

/-- A crashed thread steps for free. -/
theorem step_progress_crashed_ungranted (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) {i : ThreadId} (hcr : crashed i) (B R : OblIds) (P : IProp GF)
    (hmv : GrantsOnly (fun _ => False) mv) :
    thCarriers i B ⊢ Wit.layers R -∗ (thCarriers i ∅ -∗ Wit.creds R ={∅}=∗ P) -∗
      mprog n tc crashed mv i P := by
  iintro HB HR H
  iapply fupd_mprog
  imod Fair.counts_none (GF := GF) (Idx := Idx) with Hc
  imodintro
  iapply step_progress_crashed n tc crashed mv hcr B R ∅ (fun _ => none) P
    (hmv.mono fun _ => False.elim) $$ HB HR Hc [] [H]
  · iunfold Fair.witnesses
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  · iintro HB HC - -
    iapply H $$ HB HC

/-- A step that forks the threads `tc₁, …, tc₂ - 1` and changes the crash map from `crashed₁` to
`crashed₂`. -/
theorem step_physical (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF)
    (hn : n₁ ≤ n₂) (htc : tc₁ ≤ tc₂) (hcr₁ : ∀ j, tc₁ ≤ j → ¬crashed₁ j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁), thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) ={∅}=∗
      |=[n₂]=>m Th.nodes tc₂ (fun j => ¬crashed₁ j ∧ crashed₂ j) ∗
        (Th.nodes tc₂ (fun j => crashed₁ j ∧ ¬crashed₂ j) -∗ P)) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  dsimp only [Th.nodes]
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold, mupdBase_unfold, mphys_unfold]
  exact Model.OPreds.mphys_step_kids n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P hn htc hcr₁

/-- A step that forks the threads `tc₁, …, tc₂ - 1` and keeps the crash map. -/
theorem step_fork (n₁ n₂ tc₁ tc₂ : Nat) (crashed : ThreadId → Prop) (P : IProp GF) (hn : n₁ ≤ n₂)
    (htc : tc₁ ≤ tc₂) (hcr : ∀ j, tc₁ ≤ j → ¬crashed j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁), thActive j ∗ thKids j ∅ ∗ thCarriers j ∅)
      ={∅}=∗ |=[n₂]=>m P) ⊢ mphys n₁ n₂ tc₁ tc₂ crashed crashed P := by
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold, mupdBase_unfold, mphys_unfold]
  exact Model.OPreds.mphys_step_fork n₁ n₂ tc₁ tc₂ crashed P hn htc hcr

end Physical

/-! ## Running the model (for adequacy)

The predicates of new threads, and the model updates and rounds against `Model.modelInterp`. -/

section Adequacy

/-- New threads `tc, …, tc + m - 1`: each gets its bill, and its running handle and children
predicate if it is not crashed. -/
theorem Th.alloc_threads (Ω : Model.Obligations) (tc m : Nat) (crashed : ThreadId → Prop) :
    Model.oforest Ω tc crashed ⊢@{IProp GF} |==> (Model.oforest Ω (tc + m) crashed ∗
      [∗list] j ∈ List.range' tc m,
        (⌜¬crashed j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) := by
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold]
  exact Model.OPreds.thKids_alloc_threads Ω tc m crashed

/-- The counts of the model are the counts of the interface. -/
theorem Fair.counts_of_ofair (c : FunMap Idx Nat) :
    Model.OFair.counts c ⊢@{IProp GF} Fair.counts c := by
  rw [Fair.counts_unfold]

variable [InvGS GF] [InvDomain GF]

/-- `Model.mupd_run` through the interface. -/
theorem mupdBase_modelInterp_run (n : Nat) (γ : ThreadId → Fuel → Fuel)
    (hγ : Model.OWitInvLbMonoFair γ) (δ : Idx → Nat) (P : IProp GF) :
    (|=[n]=>m P) ⊢ ∀ (h : List Model.MEvent) (i : Nat) (Ω : Model.Obligations)
      (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)) (tc : Nat)
      (crashed : ThreadId → Prop), ⌜Model.OWitInvLb γ Ω W ∧ Model.FairInvLb δ FW⌝ →
        Model.modelInterp h i Ω W FW n tc crashed ={∅}=∗
        P ∗ ∃ h' i' Ω' W' FW',
          ⌜Model.Obligations.le Ω Ω' ∧ Model.OWitInvLb γ Ω' W' ∧ Model.FairInvLb δ FW'⌝ ∗
          Model.modelInterp (h ++ h') (i + i') Ω' W' FW' n tc crashed := by
  rw [mupdBase_unfold]
  exact Model.mupd_run n γ hγ δ P

/-- A base model update that only reads the model, which it returns unchanged. -/
theorem mupdBase_read (n : Nat) (P : IProp GF) :
    (∀ (h : List Model.MEvent) (i : Nat) (Ω : Model.Obligations) (W : Model.Witnesses)
      (FW : FairWitMap (Idx × Model.FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      Model.modelInterp h i Ω W FW n tc crashed -∗ Model.modelInterp h i Ω W FW n tc crashed ∗ P) ⊢
      |=[n]=>m P := by
  rw [mupdBase_unfold]
  exact Model.mupd_read n P

omit [InvGS GF] [InvDomain GF] in
open Iris.Std LawfulPartialMap in
/-- A live obligation is assigned in the model. -/
theorem Obl.assigned_modelInterp_lookup (k : OblId) (q : Qp) (h : List Model.MEvent) (i : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Obl.assigned (GF := GF) k q ∗ Model.modelInterp h i Ω W FW n tc crashed ⊢
      ⌜∃ a t, get? Ω k = some (Model.Obligation.assigned a t)⌝ := by
  rw [Obl.assigned_unfold]
  unfold Model.OPreds.oblAssigned Model.modelInterp
  iintro ⟨⟨-, Ha⟩, -, Hs, -⟩
  iapply Model.osat_lookup_assigned Ω k _
  iframe Hs Ha

omit [InvGS GF] [InvDomain GF] in
open Iris.Std LawfulPartialMap in
/-- A discharged obligation is discharged in the model. -/
theorem Obl.discharged_modelInterp_lookup (k : OblId) (h : List Model.MEvent) (i : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Obl.discharged (GF := GF) k ∗ Model.modelInterp h i Ω W FW n tc crashed ⊢
      ⌜get? Ω k = some Model.Obligation.discharged⌝ := by
  rw [Obl.discharged_unfold]
  unfold Model.OPreds.oblDischarged Model.modelInterp
  iintro ⟨⟨-, Hd⟩, -, Hs, -⟩
  iapply Model.osat_lookup_discharged Ω k
  iframe Hs Hd

/-- `Model.mprog_run` through the interface. -/
theorem mprog_modelInterp_run (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (δ₁ δ₂ : Idx → Nat) (hδ : ∀ f, (mv f).Rel (δ₁ f) (δ₂ f)) (P : IProp GF) :
    mprog n tc crashed mv i P ⊢ ∀ (h : List Model.MEvent) (a : Nat) (Ω₁ : Model.Obligations)
      (W₁ : Model.Witnesses) (FW₁ : FairWitMap (Idx × Model.FairWitness)),
      ⌜Model.FairInvLb δ₁ FW₁⌝ → Model.modelInterp h a Ω₁ W₁ FW₁ n tc crashed ={∅}=∗
        ∃ Ω₂, ⌜Model.Obligations.CondProgress (Model.Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
        ∀ W₂, ⌜Model.Witnesses.CondProgress Model.Witness.CondAssigned W₁ W₂ ∧
          Model.OWitInvFair Ω₂ W₂⌝ ={∅}=∗ ∃ FW₂, ⌜Model.FairInvLb δ₂ FW₂⌝ ∗
          Model.modelInterp (h ++ [(n, Ω₂)]) (a + 1) Ω₂ W₂ FW₂ n tc crashed ∗ P := by
  rw [mprog_unfold]
  exact Model.mprog_run n tc crashed mv i δ₁ δ₂ hδ P

/-- The physical round against the model: the definition of `mphys`. -/
theorem mphys_modelInterp (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (P : IProp GF) :
    mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢
      ∀ (h : List Model.MEvent) (a : Nat) (Ω : Model.Obligations)
      (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)),
      Model.modelInterp h a Ω W FW n₁ tc₁ crashed₁ ={∅}=∗
        Model.modelInterp (h ++ [(n₂, Ω)]) (a + 1) Ω W FW n₂ tc₂ crashed₁ ∗
        |=[n₂]=>m Model.mcrash n₂ tc₂ crashed₁ crashed₂ P := by
  rw [mphys_unfold, mupdBase_unfold]
  exact .rfl

/-- `Model.mphys_run` through the interface. -/
theorem mphys_modelInterp_run (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (γ : ThreadId → Fuel → Fuel) (hγ : Model.OWitInvLbMonoFair γ) (δ : Idx → Nat)
    (P : IProp GF) :
    mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢
      ∀ (h : List Model.MEvent) (a : Nat) (Ω : Model.Obligations)
      (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)),
      ⌜Model.OWitInvLb γ Ω W ∧ Model.FairInvLb δ FW⌝ →
        Model.modelInterp h a Ω W FW n₁ tc₁ crashed₁ ={∅}=∗
        P ∗ ∃ h' a' Ω' W' FW',
          ⌜Model.Obligations.le Ω Ω' ∧ Model.OWitInvLb γ Ω' W' ∧ Model.FairInvLb δ FW'⌝ ∗
          Model.modelInterp (h ++ h') (a + a') Ω' W' FW' n₂ tc₂ crashed₂ := by
  rw [mphys_unfold]
  exact Model.mphys_run n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ γ hγ δ P

variable [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [TemporalInterp Expr State Event GF]

/-- Running a model update against the model at any view, which it keeps. -/
theorem mupd_modelInterp_run (γ : ThreadId → Fuel → Fuel) (hγ : Model.OWitInvLbMonoFair γ)
    (δ : Idx → Nat) (E₁ E₂ : CoPset) (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) (g : List Model.MEvent) (v : Nat) (Ω : Model.Obligations)
    (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) (P : IProp GF) (hLb : Model.OWitInvLb γ Ω W)
    (hFLb : Model.FairInvLb δ FW) :
    (|={E₁,E₂}=>m P) ⊢
      historyTInterp h n σ tp -∗ Model.modelInterp g v Ω W FW n tc crashed ={E₁,E₂}=∗
      P ∗ historyTInterp h n σ tp ∗ ∃ g' v' Ω' W' FW',
        ⌜Model.Obligations.le Ω Ω' ∧ Model.OWitInvLb γ Ω' W' ∧ Model.FairInvLb δ FW'⌝ ∗
        Model.modelInterp (g ++ g') (v + v') Ω' W' FW' n tc crashed := by
  unfold mupd mupdFancy
  rw [mupdBase_unfold]
  iintro HP HT HM
  imod HP $$ %h %n %σ %tp HT with HP
  imod Model.mupd_run n γ hγ δ _ $$ HP %g %v %Ω %W %FW %tc %crashed
    %⟨hLb, hFLb⟩ HM with ⟨HP, %g', %v', %Ω', %W', %FW', %hle, HM⟩
  imod HP with ⟨HT, HP⟩
  imodintro
  iframe HP HT
  iexists g', v', Ω', W', FW'
  iframe HM
  ipureintro
  exact hle

end Adequacy

end Rules

/-! ## Adequacy bridges (run step)

A terminated thread owns no obligation, nor does a crashed thread. -/

section AdequacyRunStep

open Iris.Std LawfulPartialMap

variable {GF : WorldSig} {Idx : Type} [ModelGS Idx GF]

/-- A terminated thread owns no obligation of the model. -/
theorem Th.done_modelInterp_not_owner (i : ThreadId) (h : List Model.MEvent) (a : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Th.done i ∗ Model.modelInterp h a Ω W FW n tc crashed ⊢@{IProp GF}
      ⌜∀ k fu, get? Ω k ≠ some (.assigned fu i)⌝ := by
  rw [Th.done_unfold]
  unfold Model.modelInterp Model.OPreds.thDone
  iintro ⟨Hd, -, -, Hf, -, -⟩
  icases Model.oforest_done_owned Ω tc i $$ [$Hf $Hd] with %h
  ipureintro
  intro k fu hk
  exact h k (Model.Obligations.ownerOf_eq hk)

/-- A crashed thread of the pool owns no obligation of the model. -/
theorem Th.crashed_modelInterp_not_owner {crashed : ThreadId → Prop} {i : ThreadId}
    (hcr : crashed i)
    {tc : Nat} (hi : i < tc) (h : List Model.MEvent) (a : Nat) (Ω : Model.Obligations)
    (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)) (n : Nat) :
    Model.modelInterp h a Ω W FW n tc crashed ⊢@{IProp GF}
      ⌜∀ k fu, get? Ω k ≠ some (.assigned fu i)⌝ := by
  unfold Model.modelInterp
  iintro ⟨-, -, Hf, -, -⟩
  icases Model.oforest_crashed_owned Ω tc $$ Hf with %h
  ipureintro
  intro k fu hk
  exact h i hcr hi k (Model.Obligations.ownerOf_eq hk)

end AdequacyRunStep

end Lantana

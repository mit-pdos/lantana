/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.ForestPreds
public import Lantana.Model.Inv

/-! # The predicates of the interface of obligations

The predicates by which the program logic shows the obligation model to the user: the children of
a parent (`Par.kids`); a running thread, its bill and a terminated thread (`Th.*`); the
assignment, the discharge, the fuel and the invariants of an obligation (`Obl.*`); the layer, the
credits and the induction package of its witness (`Wit.*`); and the counts, the grants, the
witnesses and the credits of the fairness assumptions (`Fair.*`). Each is an irreducible
definition over the model's (`Lantana/Model/{Preds,ForestPreds,Inv}.lean`,
`Lantana/Model/Ghost/{OForestGhost,OFair}.lean`), so that a user reasons with their rules alone.
Then the predicates derived from them, and their structure: every predicate has the rank zero but
the invariant, whose rank is above that of its content; the discharge, the layers and the
witnesses are persistent; the assignment is fractional.

The rules are proved in `Lantana/ProgramLogic/Obligations/Predicates.lean` and `Forest.lean`,
which unfold the predicates through the equations of the last section (`Par.kids_unfold`, …),
and derived from those in `Witness.lean` and `ForestRules.lean`; no other file unfolds them. See
`docs/model.md`, §7.

## Main statements
`Par.kids`, `Th.active`, `Th.carriers`, `Obl.assigned`, `Obl.inv`, `Obl.variant`, `Wit.layer`,
`Fair.wit`, `Fair.outcomes` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Ordinals (Ordinal)
open Fairness.FairnessAssumption (CounterMove)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [Model.ModelIn Idx B]

/-! ## The predicates -/

/-- The children of `p` are exactly `K`. -/
@[irreducible]
def Par.kids (p : Parent) (K : OblIds) : iProp B GF := Model.OPreds.parKids p K

instance Par.kids_hasRank (p : Parent) (K : OblIds) :
    HasRank (Par.kids p K : iProp B GF) Rank.zero := by
  unfold Par.kids; infer_instance

/-- Thread `i` is running: the handle by which it terminates. -/
@[irreducible]
def Th.active (i : ThreadId) : iProp B GF := Model.OPreds.thActive i

instance Th.active_hasRank (i : ThreadId) : HasRank (Th.active i : iProp B GF) Rank.zero := by
  unfold Th.active; infer_instance

/-- The bill of thread `i`: an upper bound `D` of its children, what a step of `i` pays for. -/
@[irreducible]
def Th.carriers (i : ThreadId) (D : OblIds) : iProp B GF := Model.OForest.bill i D

instance Th.carriers_hasRank (i : ThreadId) (D : OblIds) :
    HasRank (Th.carriers i D : iProp B GF) Rank.zero := by
  unfold Th.carriers; infer_instance

/-- Thread `i` has terminated. -/
@[irreducible]
def Th.done (i : ThreadId) : iProp B GF := Model.OPreds.thDone i

instance Th.done_hasRank (i : ThreadId) : HasRank (Th.done i : iProp B GF) Rank.zero := by
  unfold Th.done; infer_instance

/-- Obligation `k` is live (`q` a fraction). -/
@[irreducible]
def Obl.assigned (k : OblId) (q : Qp) : iProp B GF := Model.OPreds.oblAssigned k q

instance Obl.assigned_hasRank (k : OblId) (q : Qp) :
    HasRank (Obl.assigned k q : iProp B GF) Rank.zero := by
  unfold Obl.assigned; infer_instance

/-- Obligation `k` is discharged. -/
@[irreducible]
def Obl.discharged (k : OblId) : iProp B GF := Model.OPreds.oblDischarged k

instance Obl.discharged_hasRank (k : OblId) :
    HasRank (Obl.discharged k : iProp B GF) Rank.zero := by
  unfold Obl.discharged; infer_instance

/-- Fuel `μ` of obligation `k` at layer `ℓ`. -/
@[irreducible]
def Obl.fuel (k : OblId) (ℓ : Layer) (μ : Measure) : iProp B GF := Model.OPreds.oblFuel k ℓ μ

instance Obl.fuel_hasRank (k : OblId) (ℓ : Layer) (μ : Measure) :
    HasRank (Obl.fuel k ℓ μ : iProp B GF) Rank.zero := by
  unfold Obl.fuel; infer_instance

/-- The proposition that the invariant `Obl.inv N k P R` holds: `P` with a quarter of the
assignment of `k` while it is assigned, `R` once it is discharged. -/
abbrev Obl.content (k : OblId) (P R : iProp B GF) : iProp B GF :=
  Model.OSat.variant k (Qp.half (Qp.half 1)) P R

section Inv

variable {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U]

/-- An invariant over the state of `k` in the namespace `N`: `P` while `k` is assigned, `R` once
it is discharged. It holds its content at the rank `r` found for it. -/
@[irreducible]
def Obl.inv (N : NSet Name) (k : OblId) (P R : iProp B GF) {r : Ordinal.{2}}
    [HasRank (Obl.content k P R) r] : iProp B GF :=
  Model.OPreds.oblInv N k P R

/-- The invariant has the rank above that of its content. -/
instance Obl.inv_hasRank (N : NSet Name) (k : OblId) (P R : iProp B GF) {r t : Ordinal.{2}}
    [HasRank (Obl.content k P R) r] [RankEq (Rank.succ r) t] : HasRank (Obl.inv N k P R) t := by
  unfold Obl.inv; infer_instance

end Inv

/-- A witness of `k` at layer `ℓ`. -/
@[irreducible]
def Wit.layer (k : OblId) (ℓ : Layer) : iProp B GF := Model.OPreds.witLayer k ℓ

instance Wit.layer_hasRank (k : OblId) (ℓ : Layer) :
    HasRank (Wit.layer k ℓ : iProp B GF) Rank.zero := by
  unfold Wit.layer; infer_instance

/-- Witness credits `a` of `k`. -/
@[irreducible]
def Wit.cred (k : OblId) (a : Fuel) : iProp B GF := Model.OPreds.witCred k a

instance Wit.cred_hasRank (k : OblId) (a : Fuel) :
    HasRank (Wit.cred k a : iProp B GF) Rank.zero := by
  unfold Wit.cred; infer_instance

/-- The witness induction of `k` at layer `ℓ` with budget `α`, carrying the fuels `F`. -/
@[irreducible]
def Wit.fuels (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) : iProp B GF :=
  Model.OPreds.witFuels k ℓ α F

instance Wit.fuels_hasRank (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (Wit.fuels k ℓ α F : iProp B GF) Rank.zero := by
  unfold Wit.fuels; infer_instance

/-- The counts of the family `c`: every `f` with `c f = some e` has been granted exactly `e`
times. -/
@[irreducible]
def Fair.counts (c : FunMap Idx Nat) : iProp B GF := Model.OFair.counts c

instance Fair.counts_hasRank (c : FunMap Idx Nat) :
    HasRank (Fair.counts c : iProp B GF) Rank.zero := by
  unfold Fair.counts; infer_instance

/-- The count of `f` alone: `f` has been granted exactly `e` times. -/
@[irreducible]
def Fair.count (f : Idx) (e : Nat) : iProp B GF := Model.OFair.count f e

instance Fair.count_hasRank (f : Idx) (e : Nat) :
    HasRank (Fair.count f e : iProp B GF) Rank.zero := by
  unfold Fair.count; infer_instance

/-- The assumption `f` has been granted at least `e` times. -/
@[irreducible]
def Fair.granted (f : Idx) (e : Nat) : iProp B GF := Model.OFair.granted f e

instance Fair.granted_hasRank (f : Idx) (e : Nat) :
    HasRank (Fair.granted f e : iProp B GF) Rank.zero := by
  unfold Fair.granted; infer_instance

/-- `k` is a fairness witness of the assumption `f`, allocated after `e` grants. -/
@[irreducible]
def Fair.wit (k : FairWitId) (f : Idx) (e : Nat) : iProp B GF := Model.OFair.wit k f e

instance Fair.wit_hasRank (k : FairWitId) (f : Idx) (e : Nat) :
    HasRank (Fair.wit k f e : iProp B GF) Rank.zero := by
  unfold Fair.wit; infer_instance

/-- Credits `a` of the fairness witness `k`. -/
@[irreducible]
def Fair.cred (k : FairWitId) (a : Fuel) : iProp B GF := Model.OFair.cred k a

instance Fair.cred_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (Fair.cred k a : iProp B GF) Rank.zero := by
  unfold Fair.cred; infer_instance

/-- The induction of the fairness witness `k` with budget `α`, carrying the fuels `F`. -/
@[irreducible]
def Fair.fuels (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) : iProp B GF :=
  Model.OFair.fuels k α F

instance Fair.fuels_hasRank (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (Fair.fuels k α F : iProp B GF) Rank.zero := by
  unfold Fair.fuels; infer_instance

/-! ## Notations -/

/-- `thKids i K`: the children of thread `i` are `K`. -/
scoped syntax:max "thKids " term:max ppSpace term:max : term
/-- `oblKids k K`: the children of obligation `k` are `K`. -/
scoped syntax:max "oblKids " term:max ppSpace term:max : term
/-- `thActive i`: thread `i` is running. -/
scoped notation:max "thActive " i:max => Th.active i
/-- `thCarriers i D`: the bill of thread `i` is `D`. -/
scoped syntax:max "thCarriers " term:max ppSpace term:max : term

scoped macro_rules
  | `(thKids $i $K) => `(Par.kids (Parent.thread $i) $K)
  | `(oblKids $k $K) => `(Par.kids (Parent.obl $k) $K)
  | `(thCarriers $i $D) => `(Th.carriers $i $D)

/-- Prints the children of a thread as `thKids i K` and of an obligation as `oblKids k K`. -/
@[scoped app_unexpander Par.kids]
meta def unexpandParKids : Lean.PrettyPrinter.Unexpander
  | `($_ (Parent.thread $i) $K) => `(thKids $i $K)
  | `($_ (Parent.obl $k) $K) => `(oblKids $k $K)
  | _ => throw ()

/-- Prints the bill of a thread as `thCarriers i D`. -/
@[scoped app_unexpander Th.carriers]
meta def unexpandThCarriers : Lean.PrettyPrinter.Unexpander
  | `($_ $i $D) => `(thCarriers $i $D)
  | _ => throw ()

/-! ## The derived predicates -/

/-- The bill of a parent: the bill of a thread, nothing for an obligation. -/
abbrev Par.bill : Parent → OblIds → iProp B GF
  | .thread i, D => Th.carriers i D
  | .obl _, _ => iprop(emp)

instance Par.bill_hasRank (p : Parent) (D : OblIds) :
    HasRank (Par.bill p D : iProp B GF) Rank.zero := by
  cases p <;> infer_instance

/-- One unit of fuel at layer `ℓ` is enough to hang below `p`. -/
def Par.below (p : Parent) (ℓ : Layer) : iProp B GF :=
  match p with
  | .thread _ => iprop(True)
  | .obl q => iprop(∃ ℓq : Layer, ⌜ℓq < ℓ⌝ ∗ Wit.layer q ℓq)

instance Par.below_hasRank (p : Parent) (ℓ : Layer) :
    HasRank (Par.below p ℓ : iProp B GF) Rank.zero := by
  cases p <;> (unfold Par.below; infer_instance)

/-- A new obligation at layer `ℓ` may be created below `p`. -/
def Par.le (p : Parent) (ℓ : Layer) : iProp B GF :=
  match p with
  | .thread _ => iprop(True)
  | .obl q => iprop(∃ ℓq : Layer, ⌜ℓq ≤ ℓ⌝ ∗ Wit.layer q ℓq)

instance Par.le_hasRank (p : Parent) (ℓ : Layer) : HasRank (Par.le p ℓ : iProp B GF) Rank.zero := by
  cases p <;> (unfold Par.le; infer_instance)

/-- `n` units of fuel of each obligation of `K`, at any layers. -/
def Obl.fuels (K : OblIds) (n : Measure) : iProp B GF :=
  iprop([∗set] k ∈ K, ∃ ℓ : Layer, Obl.fuel k ℓ n)

instance Obl.fuels_hasRank (K : OblIds) (n : Measure) :
    HasRank (Obl.fuels K n : iProp B GF) Rank.zero := by
  unfold Obl.fuels; infer_instance

/-- What opening `Obl.inv N k P R` gives: half of the assignment of `k` with `P` while `k` is
assigned, its discharge with `R` once it is discharged. -/
def Obl.variant (k : OblId) (P R : iProp B GF) : iProp B GF :=
  iprop((Obl.assigned k (Qp.half 1) ∗ P) ∨ (Obl.discharged k ∗ R))

/-- The variant has the larger rank of its two bodies. -/
instance Obl.variant_hasRank (k : OblId) (P R : iProp B GF) {r₁ r₂ t : Ordinal.{2}}
    [HasRank P r₁] [HasRank R r₂] [RankEq (max r₁ r₂) t] : HasRank (Obl.variant k P R) t := by
  unfold Obl.variant; infer_instance

theorem Obl.variant_unfold (k : OblId) (P R : iProp B GF) :
    Obl.variant k P R ⊣⊢ (Obl.assigned k (Qp.half 1) ∗ P) ∨ (Obl.discharged k ∗ R) :=
  .rfl

/-- The witnesses `R` with their layers. -/
def Wit.layers (R : OblIds) : iProp B GF := iprop([∗set] r ∈ R, ∃ ℓ : Layer, Wit.layer r ℓ)

instance Wit.layers_hasRank (R : OblIds) : HasRank (Wit.layers R : iProp B GF) Rank.zero := by
  unfold Wit.layers; infer_instance

/-- One credit for each witness of `R`, or its discharge (what a step gives back). -/
def Wit.creds (R : OblIds) : iProp B GF := iprop([∗set] r ∈ R, Wit.cred r 1 ∨ Obl.discharged r)

instance Wit.creds_hasRank (R : OblIds) : HasRank (Wit.creds R : iProp B GF) Rank.zero := by
  unfold Wit.creds; infer_instance

/-- What a move gives to the fairness witness `k` of `f`, allocated after `e` grants. -/
@[reducible] def Fair.outcome (k : FairWitId) (f : Idx) (e : Nat) : CounterMove → iProp B GF
  | .drop => iprop(Fair.cred k 1 ∨ Fair.granted f (e + 1))
  | .reset => Fair.granted f (e + 1)
  | .stay => iprop(emp)

instance Fair.outcome_hasRank (k : FairWitId) (f : Idx) (e : Nat) (m : CounterMove) :
    HasRank (Fair.outcome k f e m : iProp B GF) Rank.zero := by
  cases m <;> infer_instance

/-- A set of fairness witnesses. -/
def Fair.witnesses (Rf : FairWitIds) : iProp B GF :=
  iprop([∗set] k ∈ Rf, ∃ f e, Fair.wit k f e)

instance Fair.witnesses_hasRank (Rf : FairWitIds) :
    HasRank (Fair.witnesses Rf : iProp B GF) Rank.zero := by
  unfold Fair.witnesses; infer_instance

/-- The outcome of the moves `mv` for each fairness witness of a set (what a step gives back). -/
def Fair.outcomes (mv : Idx → CounterMove) (Rf : FairWitIds) : iProp B GF :=
  iprop([∗set] k ∈ Rf, ∃ f e, Fair.wit k f e ∗ Fair.outcome k f e (mv f))

instance Fair.outcomes_hasRank (mv : Idx → CounterMove) (Rf : FairWitIds) :
    HasRank (Fair.outcomes mv Rf : iProp B GF) Rank.zero := by
  unfold Fair.outcomes; infer_instance

/-- The nodes, running and without children, of the threads `< tc` that satisfy `φ`: what the
physical round hands in and out when the crash map changes. -/
abbrev Th.nodes (tc : Nat) (φ : ThreadId → Prop) : iProp B GF :=
  iprop([∗list] j ∈ List.range tc, ⌜φ j⌝ -∗ thActive j ∗ thKids j ∅)

instance Th.nodes_hasRank (tc : Nat) (φ : ThreadId → Prop) :
    HasRank (Th.nodes tc φ : iProp B GF) Rank.zero := by
  infer_instance

/-! ## Structural properties -/

instance Th.done_persistent (i : ThreadId) : Persistent (Th.done i : iProp B GF) := by
  unfold Th.done; infer_instance

instance Obl.assigned_fractional (k : OblId) : Fractional (Obl.assigned k : Qp → iProp B GF) where
  fractional p q := by
    unfold Obl.assigned
    exact (Model.OPreds.oblAssigned_fractional k).fractional p q

instance Obl.discharged_persistent (k : OblId) : Persistent (Obl.discharged k : iProp B GF) := by
  unfold Obl.discharged; infer_instance

instance Obl.inv_persistent {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U] (N : NSet Name)
    (k : OblId) (P R : iProp B GF) {r : Ordinal.{2}} [HasRank (Obl.content k P R) r] :
    Persistent (Obl.inv N k P R) := by
  unfold Obl.inv; infer_instance

instance Wit.layer_persistent (k : OblId) (ℓ : Layer) :
    Persistent (Wit.layer k ℓ : iProp B GF) := by
  unfold Wit.layer; infer_instance

instance Wit.layers_persistent (R : OblIds) : Persistent (Wit.layers R : iProp B GF) := by
  unfold Wit.layers; infer_instance

instance Wit.fuels_empty_persistent (k : OblId) (ℓ : Layer) (α : Fuel) :
    Persistent (Wit.fuels k ℓ α ∅ : iProp B GF) := by
  unfold Wit.fuels; infer_instance

instance Fair.granted_persistent (f : Idx) (e : Nat) :
    Persistent (Fair.granted f e : iProp B GF) := by
  unfold Fair.granted; infer_instance

instance Fair.wit_persistent (k : FairWitId) (f : Idx) (e : Nat) :
    Persistent (Fair.wit k f e : iProp B GF) := by
  unfold Fair.wit; infer_instance

instance Fair.witnesses_persistent (Rf : FairWitIds) :
    Persistent (Fair.witnesses Rf : iProp B GF) := by
  unfold Fair.witnesses; infer_instance

/-! ## Unfolding, for the rule files

The equations of the predicates with the model's, for the files of their rules
(`Lantana/ProgramLogic/Obligations/*.lean`) only. -/

theorem Par.kids_unfold : Par.kids (B := B) (GF := GF) = Model.OPreds.parKids := by
  funext p K; exact Par.kids.eq_1 p K

theorem Th.active_unfold : Th.active (B := B) (GF := GF) = Model.OPreds.thActive := by
  funext i; exact Th.active.eq_1 i

theorem Th.carriers_unfold : Th.carriers (B := B) (GF := GF) = Model.OForest.bill := by
  funext i D; exact Th.carriers.eq_1 i D

theorem Th.done_unfold : Th.done (B := B) (GF := GF) = Model.OPreds.thDone := by
  funext i; exact Th.done.eq_1 i

theorem Obl.assigned_unfold : Obl.assigned (B := B) (GF := GF) = Model.OPreds.oblAssigned := by
  funext k q; exact Obl.assigned.eq_1 k q

theorem Obl.discharged_unfold :
    Obl.discharged (B := B) (GF := GF) = Model.OPreds.oblDischarged := by
  funext k; exact Obl.discharged.eq_1 k

theorem Obl.fuel_unfold : Obl.fuel (B := B) (GF := GF) = Model.OPreds.oblFuel := by
  funext k ℓ μ; exact Obl.fuel.eq_1 k ℓ μ

theorem Obl.inv_unfold {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U] (N : NSet Name)
    (k : OblId) (P R : iProp B GF) {r : Ordinal.{2}} [HasRank (Obl.content k P R) r] :
    Obl.inv N k P R = Model.OPreds.oblInv N k P R :=
  Obl.inv.eq_1 N k P R

theorem Wit.layer_unfold : Wit.layer (B := B) (GF := GF) = Model.OPreds.witLayer := by
  funext k ℓ; exact Wit.layer.eq_1 k ℓ

theorem Wit.cred_unfold : Wit.cred (B := B) (GF := GF) = Model.OPreds.witCred := by
  funext k a; exact Wit.cred.eq_1 k a

theorem Wit.fuels_unfold : Wit.fuels (B := B) (GF := GF) = Model.OPreds.witFuels := by
  funext k ℓ α F; exact Wit.fuels.eq_1 k ℓ α F

theorem Fair.counts_unfold : Fair.counts (B := B) (GF := GF) = Model.OFair.counts := by
  funext c; exact Fair.counts.eq_1 c

theorem Fair.count_unfold : Fair.count (B := B) (GF := GF) = Model.OFair.count := by
  funext f e; exact Fair.count.eq_1 f e

theorem Fair.granted_unfold : Fair.granted (B := B) (GF := GF) = Model.OFair.granted := by
  funext f e; exact Fair.granted.eq_1 f e

theorem Fair.wit_unfold : Fair.wit (B := B) (GF := GF) = Model.OFair.wit := by
  funext k f e; exact Fair.wit.eq_1 k f e

theorem Fair.cred_unfold : Fair.cred (B := B) (GF := GF) = Model.OFair.cred := by
  funext k a; exact Fair.cred.eq_1 k a

theorem Fair.fuels_unfold : Fair.fuels (B := B) (GF := GF) = Model.OFair.fuels := by
  funext k α F; exact Fair.fuels.eq_1 k α F

theorem Par.bill_unfold : Par.bill (B := B) (GF := GF) = Model.OForest.parBill := by
  funext p D
  cases p with
  | thread i => exact congrFun (congrFun Th.carriers_unfold i) D
  | obl q => rfl

theorem Par.le_unfold (p : Parent) (ℓ : Layer) :
    Par.le (B := B) (GF := GF) p ℓ = Model.OPreds.parLe p ℓ := by
  cases p with
  | thread j => rfl
  | obl q => unfold Par.le; rw [Wit.layer_unfold]

theorem Par.below_unfold (p : Parent) (ℓ : Layer) :
    Par.below (B := B) (GF := GF) p ℓ = Model.OPreds.parBelow p ℓ := by
  cases p with
  | thread j => rfl
  | obl q => unfold Par.below; rw [Wit.layer_unfold]

theorem Fair.outcome_unfold : Fair.outcome (B := B) (GF := GF) = Model.OFair.outcome := by
  funext k f e m
  cases m <;> simp only [Fair.outcome, Model.OFair.outcome, Fair.cred_unfold, Fair.granted_unfold]

end Lantana

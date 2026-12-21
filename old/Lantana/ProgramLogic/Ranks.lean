/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Closing
public import Lantana.ProgramLogic.TemporalClass
public import Lantana.ProgramLogic.OblForestRules
public import Lantana.BaseLogic.Ranks

/-! # The program logic in the tower

The ranks of the assertions of the program logic in the tower of worlds (`HasRank` instances):
the history, the registry of temporal formulas and the predicates of the obligation forest have
the least rank, the invariant `Obl.inv N k P R` the rank above those of `P` and `R`. Then the
classes of the program logic at a world `GF` (`TemporalGS Expr State Event GF`,
`LantanaGS Expr State Event Val GF`, `lwp.CallSpec`, …), each the form at a world of a general
one `X_gen`. See `docs/program-logic.md`, §2.2. -/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

/-! ## The history

The authoritative history `histAuth` and its snapshots `histEvent`, `histLb`. -/

section History

variable {Expr State Event : Type} {GF : WorldSig} [HistGS_gen Expr State Event GF.G]

instance histAuth_hasRank (h : List (HistEntry Expr State Event)) :
    HasRank (histAuth (PROP := IProp GF) h) Rank.zero := by
  unfold histAuth; infer_instance

instance histEvent_hasRank (n : Nat) (st : HistEntry Expr State Event) :
    HasRank (histEvent (PROP := IProp GF) n st) Rank.zero := by
  unfold histEvent; infer_instance

instance histLb_hasRank (h : List (HistEntry Expr State Event)) :
    HasRank (histLb (PROP := IProp GF) h) Rank.zero := by
  unfold histLb; infer_instance

end History

/-! ## The registry

The authoritative registry `regAuth`, its snapshots `regLb` and `regIdx` and its base
`regBase`. -/

section Registry

variable {Expr State Event : Type} {GF : WorldSig} [RegGS_gen Expr State Event GF.I GF.G]

instance regAuth_hasRank (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    HasRank (regAuth (PROP := IProp GF) l) Rank.zero := by
  unfold regAuth; infer_instance

instance regLb_hasRank (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    HasRank (regLb (PROP := IProp GF) l) Rank.zero := by
  unfold regLb; infer_instance

instance regIdx_hasRank (j p : Nat) (e : RegEntry GF.I (EventCfg Expr State Event)) :
    HasRank (regIdx (PROP := IProp GF) j p e) Rank.zero := by
  unfold regIdx; infer_instance

instance regBase_hasRank (q : Qp) (m : Nat) :
    HasRank (regBase (PROP := IProp GF) (Expr := Expr) (State := State) (Event := Event) q m)
      Rank.zero := by
  unfold regBase; infer_instance

end Registry

/-! ## Ranks of the forest's predicates

The predicates of the interface and those derived in its file have the least rank; the invariant
`Obl.inv N k P R`, stored under any label, fits at the rank above the label's (`Obl.fits_inv`). -/

section Interface

open Iris.BI
open Fairness.FairnessAssumption (CounterMove)
open scoped Lantana.Measure

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

instance Par.kids_hasRank (p : Parent) (K : OblIds) :
    HasRank (Par.kids (PROP := IProp GF) p K) Rank.zero := by
  unfold Par.kids; infer_instance

instance Th.active_hasRank (i : ThreadId) : HasRank (Th.active (PROP := IProp GF) i) Rank.zero := by
  unfold Th.active; infer_instance

instance Th.carriers_hasRank (i : ThreadId) (B : OblIds) :
    HasRank (Th.carriers (PROP := IProp GF) i B) Rank.zero := by
  unfold Th.carriers; infer_instance

instance Par.bill_hasRank (p : Parent) (B : OblIds) :
    HasRank (Par.bill (PROP := IProp GF) p B) Rank.zero := by
  cases p <;> infer_instance

instance Th.done_hasRank (i : ThreadId) : HasRank (Th.done (PROP := IProp GF) i) Rank.zero := by
  unfold Th.done; infer_instance

instance Obl.assigned_hasRank (k : OblId) (q : Qp) :
    HasRank (Obl.assigned (PROP := IProp GF) k q) Rank.zero := by
  unfold Obl.assigned; infer_instance

instance Obl.discharged_hasRank (k : OblId) :
    HasRank (Obl.discharged (PROP := IProp GF) k) Rank.zero := by
  unfold Obl.discharged; infer_instance

instance Obl.fuel_hasRank (k : OblId) (ℓ : Layer) (μ : Measure) :
    HasRank (Obl.fuel (PROP := IProp GF) k ℓ μ) Rank.zero := by
  unfold Obl.fuel; infer_instance

instance Obl.inv_hasRank [InvGS GF] (N : Namespace) (k : OblId) (P R : IProp GF)
    {r₁ r₂ r t : GF.I} [HasRank P r₁] [HasRank R r₂] [e : RankEq (max r₁ r₂) r]
    [RankEq (Rank.succ r) t] : HasRank (Obl.inv N k P R) t := by
  obtain ⟨rfl⟩ := e
  unfold Obl.inv; infer_instance

theorem Obl.fits_inv [InvGS GF] (N : Namespace) (k : OblId) (P R : IProp GF)
    {c : GF.Labels} [Stored (Obl.content k P R) c] :
    Fits (Rank.succ c.1) (Obl.inv N k P R) := by
  unfold Obl.inv Model.OPreds.oblInv Model.OSat.oinv Lantana.inv
  exact Fits.sep (HasRank.fits_of_le (Rank.zero_le _)) (fits_invL N c)

instance Wit.layer_hasRank (k : OblId) (ℓ : Layer) :
    HasRank (Wit.layer (PROP := IProp GF) k ℓ) Rank.zero := by
  unfold Wit.layer; infer_instance

instance Wit.cred_hasRank (k : OblId) (a : Fuel) :
    HasRank (Wit.cred (PROP := IProp GF) k a) Rank.zero := by
  unfold Wit.cred; infer_instance

instance Wit.fuels_hasRank (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (Wit.fuels (PROP := IProp GF) k ℓ α F) Rank.zero := by
  unfold Wit.fuels; infer_instance

instance Fair.counts_hasRank (c : FunMap Idx Nat) :
    HasRank (Fair.counts (PROP := IProp GF) c) Rank.zero := by
  unfold Fair.counts; infer_instance

instance Fair.count_hasRank (f : Idx) (e : Nat) :
    HasRank (Fair.count (PROP := IProp GF) f e) Rank.zero := by
  unfold Fair.count; infer_instance

instance Fair.granted_hasRank (f : Idx) (e : Nat) :
    HasRank (Fair.granted (PROP := IProp GF) f e) Rank.zero := by
  unfold Fair.granted; infer_instance

instance Fair.wit_hasRank (k : FairWitId) (f : Idx) (e : Nat) :
    HasRank (Fair.wit (PROP := IProp GF) k f e) Rank.zero := by
  unfold Fair.wit; infer_instance

instance Fair.cred_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (Fair.cred (PROP := IProp GF) k a) Rank.zero := by
  unfold Fair.cred; infer_instance

instance Fair.fuels_hasRank (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (Fair.fuels (PROP := IProp GF) k α F) Rank.zero := by
  unfold Fair.fuels; infer_instance

instance Fair.outcome_hasRank (k : FairWitId) (f : Idx) (e : Nat) (m : CounterMove) :
    HasRank (Fair.outcome (PROP := IProp GF) k f e m) Rank.zero := by
  cases m <;> infer_instance

instance Par.below_hasRank (p : Parent) (ℓ : Layer) :
    HasRank (Par.below (PROP := IProp GF) p ℓ) Rank.zero := by
  cases p <;> (unfold Par.below; infer_instance)

instance Par.le_hasRank (p : Parent) (ℓ : Layer) :
    HasRank (Par.le (PROP := IProp GF) p ℓ) Rank.zero := by
  cases p <;> (unfold Par.le; infer_instance)

instance Obl.fuels_hasRank (K : OblIds) (n : Measure) :
    HasRank (Obl.fuels (PROP := IProp GF) K n) Rank.zero := by
  unfold Obl.fuels; infer_instance

instance Wit.layers_hasRank (R : OblIds) : HasRank (Wit.layers (PROP := IProp GF) R) Rank.zero := by
  unfold Wit.layers; infer_instance

instance Wit.creds_hasRank (R : OblIds) : HasRank (Wit.creds (PROP := IProp GF) R) Rank.zero := by
  unfold Wit.creds; infer_instance

instance Fair.witnesses_hasRank (Rf : FairWitIds) :
    HasRank (Fair.witnesses (PROP := IProp GF) Rf) Rank.zero := by
  unfold Fair.witnesses; infer_instance

instance Fair.outcomes_hasRank (mv : Idx → CounterMove) (Rf : FairWitIds) :
    HasRank (Fair.outcomes (PROP := IProp GF) mv Rf) Rank.zero := by
  unfold Fair.outcomes; infer_instance

end Interface

/-! ## Ranks of the derived predicates

The propositions of the tower are discrete, so the model update is also a homomorphism of
separating conjunctions (`mupd_sep_homomorphism`). -/

section Derived

open Iris.BI
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

instance Obl.variant_hasRank (k : OblId) (P R : IProp GF) {r₁ r₂ t : GF.I} [HasRank P r₁]
    [HasRank R r₂] [RankEq (max r₁ r₂) t] : HasRank (Obl.variant k P R) t := by
  unfold Obl.variant; infer_instance

instance Fair.countsOn_hasRank (S : Idx → Prop) (c : Idx → Nat) :
    HasRank (Fair.countsOn (PROP := IProp GF) S c) Rank.zero := by
  unfold Fair.countsOn; infer_instance

instance embedFuels_hasRank {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (F : OblMap (Layer × Measure)) : HasRank (embedFuels (PROP := IProp GF) hwf a F) Rank.zero := by
  unfold embedFuels; infer_instance

/-- The model update at a mask maps `∗` and `emp` of the tower into themselves. -/
instance mupd_sep_homomorphism {Expr State Event : Type} [InvGS GF]
    [TemporalGS_gen Expr State Event GF.I GF.G] [StateInterp_gen Expr State Event (IProp GF)]
    [TemporalInterp_gen Expr State Event (IProp GF)] (E : CoPset) :
    Algebra.MonoidHomomorphism (M₁ := IProp GF) BIBase.sep BIBase.sep BIBase.emp BIBase.emp
      (flip Entails) (mupd (Expr := Expr) (State := State) E E) where
  rel_refl := .rfl
  rel_trans := flip .trans
  op_proper := sep_mono
  map_ne := ⟨by rintro _ _ _ h; exact (h : _ = _) ▸ rfl⟩
  map_op := mupd_sep
  map_unit := mupd_intro

end Derived

/-! ## The classes at a world -/

section AtWorld

open Iris.ProgramLogic

universe u v

/-- The ghost state of the history, at a world. -/
abbrev HistGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  HistGS_gen Expr State Event GF.G

/-- The state interpretation, at a world. -/
abbrev StateInterp (Expr State Event : Type) (GF : WorldSig.{u}) :=
  StateInterp_gen Expr State Event (IProp GF)

/-- The cameras of the registry, before allocation, at a world. -/
abbrev RegGpreS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  RegGpreS_gen Expr State Event GF.I GF.G

/-- The ghost state of the registry, at a world. -/
abbrev RegGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  RegGS_gen Expr State Event GF.I GF.G

/-- The ghost state of the temporal layer, at a world. -/
abbrev TemporalGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  TemporalGS_gen Expr State Event GF.I GF.G

/-- The interpretation of the temporal layer, at a world. -/
abbrev TemporalInterp (Expr State Event : Type) (GF : WorldSig.{u}) {Idx : Type}
    [ModelGS Idx GF] [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF] :=
  TemporalInterp_gen Expr State Event (IProp GF)

/-- The ghost state of the judgment, at a world. -/
abbrev LantanaGS (Expr State Event Val : Type) (GF : WorldSig.{u})
    [Language Expr State Event Val] [Crash Expr State Event Val] :=
  LantanaGS_gen Expr State Event Val GF.I (IProp GF)

/-- Coinduction hypotheses, at a world. -/
abbrev lwp.Hyp (Expr Val : Type) (GF : WorldSig.{u}) := lwp.Hyp_gen Expr Val (IProp GF)

/-- Curried families on the arguments of `lWP`, at a world. -/
abbrev lwp.Family (Expr Val : Type) (GF : WorldSig.{u}) := lwp.Family_gen Expr Val (IProp GF)

/-- Call specifications, at a world. -/
abbrev lwp.CallSpec (Expr Val : Type) (GF : WorldSig.{u}) [ToVal Expr Val] :=
  lwp.CallSpec_gen Expr Val (IProp GF)

namespace lwp.CallSpec

/- The constructions and rules of call specifications that a client at a world names: the order,
the calls and the closing theorems. The definitions on a specification (`Sub`, `Implemented`,
`ImplementedBy`, `family`, `Frames`) are reached by dot notation through the abbreviation, and
the lemmas about `call` are internal to the closing theorems. -/
export lwp.CallSpec_gen (triples le_refl le_trans empty_le le_union_left le_union_right union_le
  union_mono lwp_call_le lwp_call_of_sub lwp_call_triples lwp_close lwp_close_guarded
  lwp_close_union lwp_close_frame lwp_close_family lwp_close_triples lwp_close_triples_frame)

end lwp.CallSpec

end AtWorld

end Lantana

namespace Lantana.WorldSig.withLabels

universe u

variable {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)} [NoStepIndex.NativeLabel U]

/-- The cameras of the registry, before allocation, at a world with labels: those at its
signature `G` with the ordinals as levels. -/
instance regGpreS {Expr State Event : Type}
    [h : Lantana.RegGpreS_gen Expr State Event Ordinals.Ordinal.{u} G] :
    Lantana.RegGpreS_gen Expr State Event (withLabels G U).I (withLabels G U).G := h

end Lantana.WorldSig.withLabels

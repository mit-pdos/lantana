/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligations.OSat
public import Lantana.BaseLogic.Obligations.OWit
public import Lantana.BaseLogic.Obligations.OInv
public import Lantana.BaseLogic.Obligations.ModelHistory
public import Lantana.BaseLogic.Obligations.OPredsBase
public import Lantana.BaseLogic.Obligations.OForest
public import Lantana.BaseLogic.Obligations.OFair
public import Lantana.BaseLogic.Obligations.MUpd
public import Lantana.BaseLogic.Obligations.OPreds
public import Lantana.BaseLogic.Ranks.Invariants

/-! # The ranks of the obligation model

In the tower, the assertions of the obligation model own ghost state in the base and have the
least rank: the obligation state and `osat`, the witnesses and `owit`, the model history, the
predicates on obligations and witnesses, the forest and `oforest`, the fair witnesses and
`ofair`, the model interpretation `modelInterp`, and the parent and thread assertions. A variant
(`OSat.variant k q P R`, `oblVariant k P R`) has the larger rank of `P` and `R`, and an
obligation invariant over it the next rank. See `docs/model.md`, §8. -/

@[expose] public noncomputable section

/-! ## The obligation state -/

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

namespace OSat

variable {GF : WorldSig} [OSatGS_gen GF.G]

instance boundOwn_hasRank (γ : GName) (β : Fuel) :
    HasRank (boundOwn (PROP := IProp GF) γ β) Rank.zero := by
  unfold boundOwn; infer_instance

instance bankOwn_hasRank (γ : GName) (x : Bank Fuel) :
    HasRank (bankOwn (PROP := IProp GF) γ x) Rank.zero := by
  unfold bankOwn; infer_instance

instance names_hasRank (k : OblId) (ns : OblNames) :
    HasRank (names (PROP := IProp GF) k ns) Rank.zero := by
  unfold names; infer_instance

instance elem_hasRank (k : OblId) : HasRank (elem (PROP := IProp GF) k) Rank.zero := by
  unfold elem; infer_instance

instance bound_hasRank (k : OblId) (β : Fuel) :
    HasRank (bound (PROP := IProp GF) k β) Rank.zero := by
  unfold bound; infer_instance

instance assigned_hasRank (k : OblId) (q : Qp) :
    HasRank (assigned (PROP := IProp GF) k q) Rank.zero := by
  unfold assigned; infer_instance

instance discharged_hasRank (k : OblId) : HasRank (discharged (PROP := IProp GF) k) Rank.zero := by
  unfold discharged; infer_instance

instance fuel_hasRank (k : OblId) (a : Fuel) : HasRank (fuel (PROP := IProp GF) k a) Rank.zero := by
  unfold fuel; infer_instance

instance supply_hasRank (k : OblId) (a : Fuel) (q : Qp) :
    HasRank (supply (PROP := IProp GF) k a q) Rank.zero := by
  unfold supply; infer_instance

instance stateAuth_hasRank (S : OblMap Bool) :
    HasRank (stateAuth (PROP := IProp GF) S) Rank.zero := by
  unfold stateAuth; infer_instance

instance namesAuth_hasRank (Ns : OblMap OblNames) :
    HasRank (namesAuth (PROP := IProp GF) Ns) Rank.zero := by
  unfold namesAuth; infer_instance

instance oblInv_hasRank (k : OblId) (g : Obligation) :
    HasRank (oblInv (PROP := IProp GF) k g) Rank.zero := by
  cases g <;> unfold oblInv <;> infer_instance

end OSat

section Osat

variable {GF : WorldSig} [OSatGS_gen GF.G]

instance osat_hasRank (Ω : Obligations) : HasRank (osat (PROP := IProp GF) Ω) Rank.zero := by
  unfold osat; infer_instance

end Osat

end Lantana.Model

/-! ## The witnesses -/

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

namespace OWit

variable {GF : WorldSig} [OWitGS_gen GF.G]

instance names_hasRank (k : OblId) (γ : GName) :
    HasRank (names (PROP := IProp GF) k γ) Rank.zero := by
  unfold names; infer_instance

instance namesAuth_hasRank (Ns : OblMap GName) :
    HasRank (namesAuth (PROP := IProp GF) Ns) Rank.zero := by
  unfold namesAuth; infer_instance

instance credOwn_hasRank (γ : GName) (x : BCred Fuel) :
    HasRank (credOwn (PROP := IProp GF) γ x) Rank.zero := by
  unfold credOwn; infer_instance

instance bound_hasRank (k : OblId) (ℵ : Fuel) :
    HasRank (bound (PROP := IProp GF) k ℵ) Rank.zero := by
  unfold bound; infer_instance

instance cred_hasRank (k : OblId) (a : Fuel) : HasRank (cred (PROP := IProp GF) k a) Rank.zero := by
  unfold cred; infer_instance

instance witInv_hasRank [OSatGS_gen GF.G] (k : OblId) (w : Witness) :
    HasRank (witInv (PROP := IProp GF) k w) Rank.zero := by
  cases w <;> infer_instance

end OWit

section Owit

variable {GF : WorldSig} [OSatGS_gen GF.G] [OWitGS_gen GF.G]

instance owit_hasRank (W : Witnesses) : HasRank (owit (PROP := IProp GF) W) Rank.zero := by
  unfold owit; infer_instance

end Owit

end Lantana.Model

/-! ## Obligation invariants -/

namespace Lantana.Model

open Iris Iris.BI NoStepIndex

variable {GF : WorldSig} [OSatGS_gen GF.G]

namespace OSat

instance variant_hasRank (k : OblId) (q : Qp) (P R : IProp GF) {r₁ r₂ t : GF.I}
    [HasRank P r₁] [HasRank R r₂] [RankEq (max r₁ r₂) t] :
    HasRank (variant k q P R) t := by
  unfold variant; infer_instance

instance oinv_hasRank [InvGS GF] (N : Namespace) (k : OblId) (q : Qp) (P R : IProp GF)
    {r₁ r₂ r t : GF.I} [HasRank P r₁] [HasRank R r₂] [e : RankEq (max r₁ r₂) r]
    [RankEq (Rank.succ r) t] : HasRank (oinv N k q P R) t := by
  obtain ⟨rfl⟩ := e
  unfold oinv; infer_instance

end OSat

end Lantana.Model

/-! ## The model history -/

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

namespace MHist

variable {GF : WorldSig} [MHistGS_gen GF.G]

open MonoList

instance auth_hasRank (h : List MEvent) : HasRank (auth (PROP := IProp GF) h) Rank.zero := by
  unfold auth; infer_instance

instance event_hasRank (i : Nat) (e : MEvent) :
    HasRank (event (PROP := IProp GF) i e) Rank.zero := by
  unfold event; infer_instance

end MHist

section Interp

variable {GF : WorldSig} [MHistGS_gen GF.G]

instance modelHistoryInterp_hasRank (h : List MEvent) (i n : Nat) (Ω : Obligations) :
    HasRank (modelHistoryInterp (PROP := IProp GF) h i n Ω) Rank.zero := by
  unfold modelHistoryInterp; infer_instance

instance eventObl_hasRank (i : Nat) (e : MEvent) (k : OblId) (o : Obligation) :
    HasRank (eventObl (PROP := IProp GF) i e k o) Rank.zero := by
  unfold eventObl; infer_instance

end Interp

end Lantana.Model

/-! ## The predicates on obligations and witnesses -/

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

open scoped Lantana.Measure

namespace OPreds

variable {GF : WorldSig} [OSatGS_gen GF.G]

instance oblAssigned_hasRank (k : OblId) (q : Qp) :
    HasRank (oblAssigned (PROP := IProp GF) k q) Rank.zero := by
  unfold oblAssigned; infer_instance

instance oblDischarged_hasRank (k : OblId) :
    HasRank (oblDischarged (PROP := IProp GF) k) Rank.zero := by
  unfold oblDischarged; infer_instance

instance oblFuelVal_hasRank (k : OblId) (α : Fuel) :
    HasRank (oblFuelVal (PROP := IProp GF) k α) Rank.zero := by
  unfold oblFuelVal; infer_instance

instance oblFuel_hasRank (k : OblId) (ℓ : Layer) (μ : Measure) :
    HasRank (oblFuel (PROP := IProp GF) k ℓ μ) Rank.zero := by
  unfold oblFuel; infer_instance

instance oblShare_hasRank (k : OblId) : HasRank (oblShare (PROP := IProp GF) k) Rank.zero := by
  unfold oblShare; infer_instance

instance oblVariant_hasRank (k : OblId) (P R : IProp GF) {r₁ r₂ t : GF.I} [HasRank P r₁]
    [HasRank R r₂] [RankEq (max r₁ r₂) t] :
    HasRank (oblVariant (PROP := IProp GF) k P R) t := by
  unfold oblVariant; infer_instance

instance witBoundVal_hasRank [OWitGS_gen GF.G] (k : OblId) (α : Fuel) :
    HasRank (witBoundVal (PROP := IProp GF) k α) Rank.zero := by
  unfold witBoundVal; infer_instance

instance witCred_hasRank [OWitGS_gen GF.G] (k : OblId) (a : Fuel) :
    HasRank (witCred (PROP := IProp GF) k a) Rank.zero := by
  unfold witCred; infer_instance

instance witLayer_hasRank [OWitGS_gen GF.G] (k : OblId) (ℓ : Layer) :
    HasRank (witLayer (PROP := IProp GF) k ℓ) Rank.zero := by
  unfold witLayer; infer_instance

instance collectFuels_hasRank (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (collectFuels (PROP := IProp GF) α F) Rank.zero := by
  unfold collectFuels; infer_instance

instance witFuels_hasRank [OWitGS_gen GF.G] (k : OblId) (ℓ : Layer) (α : Fuel)
    (F : OblMap (Layer × Measure)) :
    HasRank (witFuels (PROP := IProp GF) k ℓ α F) Rank.zero := by
  unfold witFuels; infer_instance

instance oblInv_hasRank [InvGS GF] (N : Namespace) (k : OblId) (P R : IProp GF)
    {r₁ r₂ r t : GF.I} [HasRank P r₁] [HasRank R r₂] [e : RankEq (max r₁ r₂) r]
    [RankEq (Rank.succ r) t] : HasRank (oblInv N k P R) t := by
  obtain ⟨rfl⟩ := e
  unfold oblInv; infer_instance

end OPreds

end Lantana.Model

/-! ## The obligation forest -/

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

namespace OForest

variable {GF : WorldSig} [OForestGS_gen GF.G]

instance kids_hasRank (p : Parent) (K : OblIds) :
    HasRank (kids (PROP := IProp GF) p K) Rank.zero := by
  unfold kids; infer_instance

instance kidsAuth_hasRank (M : ParentMap OblIds) :
    HasRank (kidsAuth (PROP := IProp GF) M) Rank.zero := by
  unfold kidsAuth; infer_instance

instance exec_hasRank (i : ThreadId) (q : Qp) :
    HasRank (exec (PROP := IProp GF) i q) Rank.zero := by
  unfold exec; infer_instance

instance done_hasRank (i : ThreadId) : HasRank (done (PROP := IProp GF) i) Rank.zero := by
  unfold done; infer_instance

instance statusAuth_hasRank (T : ThreadMap ThreadStatus) :
    HasRank (statusAuth (PROP := IProp GF) T) Rank.zero := by
  unfold statusAuth; infer_instance

instance bill_hasRank (i : ThreadId) (B : OblIds) :
    HasRank (bill (PROP := IProp GF) i B) Rank.zero := by
  unfold bill; infer_instance

instance billAuth_hasRank (C : ThreadMap OblIds) :
    HasRank (billAuth (PROP := IProp GF) C) Rank.zero := by
  unfold billAuth; infer_instance

instance parBill_hasRank (p : Parent) (B : OblIds) :
    HasRank (parBill (PROP := IProp GF) p B) Rank.zero := by
  cases p <;> unfold parBill <;> infer_instance

end OForest

namespace OForest

variable {GF : WorldSig} [OForestGS_gen GF.G]

instance threadInv_hasRank (Ω : Obligations) (Par : OblMap Parent) (i : ThreadId) :
    HasRank (threadInv (PROP := IProp GF) Ω Par i) Rank.zero := by
  unfold threadInv; infer_instance

instance node_hasRank (i : ThreadId) : HasRank (node (PROP := IProp GF) i) Rank.zero := by
  unfold node; infer_instance

instance crashedInv_hasRank (crashed : ThreadId → Prop) (i : ThreadId) :
    HasRank (crashedInv (PROP := IProp GF) crashed i) Rank.zero := by
  unfold crashedInv; infer_instance

end OForest

section Nodes

variable {GF : WorldSig} [OSatGS_gen GF.G]

instance OForest.oblPiece_hasRank (Ω : Obligations) (x : OblId) (p : Parent) :
    HasRank (OForest.oblPiece (PROP := IProp GF) Ω x p) Rank.zero := by
  cases p <;> unfold OForest.oblPiece <;> infer_instance

instance OForest.oblNode_hasRank (Ω : Obligations) (x : OblId) (p : Parent) :
    HasRank (OForest.oblNode (PROP := IProp GF) Ω x p) Rank.zero := by
  unfold OForest.oblNode; infer_instance

instance OForest.oblPieceStepped_hasRank (Ω : Obligations) (i : ThreadId) (x : OblId)
    (p : Parent) :
    HasRank (OForest.oblPieceStepped (PROP := IProp GF) Ω i x p) Rank.zero := by
  cases p <;> unfold OForest.oblPieceStepped <;> infer_instance

instance OForest.oblNodeStepped_hasRank (Ω : Obligations) (i : ThreadId) (x : OblId) (p : Parent) :
    HasRank (OForest.oblNodeStepped (PROP := IProp GF) Ω i x p) Rank.zero := by
  unfold OForest.oblNodeStepped; infer_instance

end Nodes

section Oforest

variable {GF : WorldSig} [OSatGS_gen GF.G] [OForestGS_gen GF.G] {crashed : ThreadId → Prop}

instance oforest_hasRank (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) :
    HasRank (oforest (PROP := IProp GF) Ω tc crashed) Rank.zero := by
  unfold oforest; infer_instance

end Oforest

end Lantana.Model

/-! ## Fair witnesses -/

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

open Fairness.FairnessAssumption (CounterMove GrantsOnly)

open scoped Lantana.Measure

attribute [local instance] OFairGpreS_gen.witG OFairGpreS_gen.recordG OFairGpreS_gen.countsG
  OFairGS_gen.witGS

namespace OFair

variable {Idx : Type} {GF : WorldSig} [OFairGS_gen Idx GF.G]

instance granted_hasRank (f : Idx) (e : Nat) :
    HasRank (granted (PROP := IProp GF) f e) Rank.zero := by
  unfold granted; infer_instance

instance counts_hasRank (c : FunMap Idx Nat) : HasRank (counts (PROP := IProp GF) c) Rank.zero := by
  unfold counts; infer_instance

instance count_hasRank (f : Idx) (e : Nat) : HasRank (count (PROP := IProp GF) f e) Rank.zero := by
  unfold count; infer_instance

instance bound_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (bound (PROP := IProp GF) k a) Rank.zero := by
  unfold bound; infer_instance

instance wit_hasRank (k : FairWitId) (f : Idx) (e : Nat) :
    HasRank (wit (PROP := IProp GF) k f e) Rank.zero := by
  unfold wit; infer_instance

instance cred_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (cred (PROP := IProp GF) k a) Rank.zero := by
  unfold cred; infer_instance

instance countsAuth_hasRank (E : Idx → Nat) :
    HasRank (countsAuth (PROP := IProp GF) E) Rank.zero := by
  unfold countsAuth; infer_instance

instance recordAuth_hasRank (Rs : FairWitMap (Idx × Nat)) :
    HasRank (recordAuth (PROP := IProp GF) Rs) Rank.zero := by
  unfold recordAuth; infer_instance

instance witInv_hasRank (E : Idx → Nat) (k : FairWitId) (f : Idx) (w : FairWitness) :
    HasRank (witInv (PROP := IProp GF) E k f w) Rank.zero := by
  cases w <;> infer_instance

instance outcome_hasRank (k : FairWitId) (f : Idx) (e : Nat) (m : CounterMove) :
    HasRank (outcome (PROP := IProp GF) k f e m) Rank.zero := by
  cases m <;> infer_instance

end OFair

section Ofair

variable {Idx : Type} {GF : WorldSig} [OFairGS_gen Idx GF.G]

instance ofair_hasRank (FW : FairWitMap (Idx × FairWitness)) :
    HasRank (ofair (PROP := IProp GF) FW) Rank.zero := by
  unfold ofair; infer_instance

end Ofair

namespace OFair

variable {Idx : Type} {GF : WorldSig} [OSatGS_gen GF.G] [OFairGS_gen Idx GF.G]

instance fuels_hasRank (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (fuels (PROP := IProp GF) k α F) Rank.zero := by
  unfold fuels; infer_instance

end OFair

end Lantana.Model

/-! ## The model interpretation -/

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Lantana.Model

open Fairness.FairnessAssumption (CounterMove)

namespace Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

section ModelInterp

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

instance modelInterp_hasRank (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    HasRank (modelInterp (PROP := IProp GF) h i Ω W FW n tc crashed) Rank.zero := by
  unfold modelInterp; infer_instance

end ModelInterp

end Model

end Lantana

/-! ## The parent and thread assertions -/

namespace Lantana.Model.OPreds

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

open Fairness.FairnessAssumption (CounterMove GrantsOnly)

open scoped Lantana.Measure

variable {GF : WorldSig}

section Defs

variable [OSatGS_gen GF.G] [OForestGS_gen GF.G]

instance parSelf_hasRank (p : Parent) : HasRank (parSelf (PROP := IProp GF) p) Rank.zero := by
  cases p <;> unfold parSelf <;> infer_instance

instance parKids_hasRank (p : Parent) (K : OblIds) :
    HasRank (parKids (PROP := IProp GF) p K) Rank.zero := by
  unfold parKids; infer_instance

instance thActive_hasRank (i : ThreadId) : HasRank (thActive (PROP := IProp GF) i) Rank.zero := by
  unfold thActive; infer_instance

instance thDone_hasRank (i : ThreadId) : HasRank (thDone (PROP := IProp GF) i) Rank.zero := by
  unfold thDone; infer_instance

end Defs

end Lantana.Model.OPreds

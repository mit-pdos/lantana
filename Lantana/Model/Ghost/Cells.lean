/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Agree
public import Lantana.Algebra.Bank
public import Lantana.Algebra.BCred
public import Lantana.Lib.GhostMapAt
public import Lantana.Lib.MonoListAt
public import Lantana.Lib.MonoNatAt
public import Lantana.Model.Obligations.Obligation

/-! # The cells of the obligation model

The ghost state of the obligation model is a component of the base, `ModelR Idx`, for fairness
assumptions indexed by `Idx`, in groups:

* the obligations (`OSatR`): the map of states, the map of the names of each obligation's cells,
  and the cells of each obligation, its bound (`Agree (DiscreteO Fuel)`) and its bank
  (`Bank Fuel`);
* the witnesses (`OWitR`): the map of the names of each witness's credits, and the credits
  (`BCred Fuel`);
* the forest (`OForestR`): the maps of children, of the status of the threads and of their bills;
* the history of the model, an append-only list of events (`MEvent`);
* the fairness witnesses (`OFairR Idx`): a second copy of `OWitR`, the map of records and the
  counts of the assumptions (`Idx → MonoNat`).

The maps, the history and the counts are fixed once per development and have no ghost name. The
bound and the bank of an obligation and the credits of a witness are created with it: their cells
are maps of names (`GenMap`), owned by `ownNamed` at their component.

A base `B` holds them when `ModelIn Idx B`, which instance search finds in a product of bases.
Each cell is a component of `B`, one declaration from `ModelIn.toComponent` (`ModelIn.oblState`,
…), not an instance: two cells share an algebra. The laws of a cell are those of
`Lantana/Lib/{GhostMapAt,MonoListAt,MonoNatAt}.lean` at its component. The groups are definitions
with their own algebra: instance search does not find the algebra of a product of fourteen
algebras.

The initial element `modelInit Idx n` holds the whole authority of every cell, empty but for the
history, which is the one event `(n, ∅)`, and the counts, which are zero; `ownBaseIn_modelInit`
gives its cells.

## Main statements
`ModelR`, `ModelIn`, `modelInit_valid`, `ownBaseIn_modelInit`, `exists_model_init` -/

@[expose] public noncomputable section

namespace Lantana.Model
open Iris Iris.BI Iris.Std ORA NoStepIndex
open Ordinals (Ordinal)

universe v v₁ v₂

/-! ## The types of the cells -/

/-- The status of a thread in the status map of the forest. -/
inductive ThreadStatus where
  /-- The thread runs. -/
  | running
  /-- The thread has terminated. -/
  | done
  deriving DecidableEq

/-- Finite maps from parents (the map of children of the forest). -/
abbrev ParentMap (V : Type _) := Std.ExtTreeMap Parent V compare

/-- The ghost names of the cells of one obligation: its bound and its bank. -/
structure OblNames where
  /-- The ghost name of the bound (`Agree (DiscreteO Fuel)`). -/
  bound : GName
  /-- The ghost name of the bank of fuel (`Bank Fuel`). -/
  bank : GName
  deriving DecidableEq

/-- An event of the history of the model: the number of threads and the obligations. -/
abbrev MEvent := Nat × Obligations

/-! ## The algebras of the groups -/

/-- The cells of the obligations: the map of states (`true` once discharged), the map of the names
of each obligation's cells, and the named bounds and banks. -/
def OSatR : Type 2 :=
  GhostMapR OblId Bool OblMap × GhostMapR OblId OblNames OblMap ×
    GenMap (Agree (DiscreteO Fuel)) × GenMap (Bank Fuel)

/-- Found in one step. -/
instance OSatR.instUCMRA : UCMRA OSatR := by unfold OSatR; infer_instance

/-- The cells of the witnesses: the map of the names of each witness's credits, and the named
credits. -/
abbrev OWitR : Type 2 := GhostMapR OblId GName OblMap × GenMap (BCred Fuel)

/-- The cells of the forest: the maps of children, of the status of the threads and of their
bills. -/
def OForestR : Type :=
  GhostMapR Parent OblIds ParentMap × GhostMapR ThreadId ThreadStatus ThreadMap ×
    GhostMapR ThreadId OblIds ThreadMap

/-- Found in one step. -/
instance OForestR.instUCMRA : UCMRA OForestR := by unfold OForestR; infer_instance

/-- The cells of the fairness witnesses: a copy of the cells of the witnesses for their credits,
the map of records (the assumption and its count at the allocation), and the counts of the
assumptions. -/
def OFairR (Idx : Type) : Type 2 :=
  OWitR × GhostMapR FairWitId (Idx × Nat) FairWitMap × (Idx → MonoNat)

/-- Found in one step. -/
instance OFairR.instUCMRA {Idx : Type} : UCMRA (OFairR Idx) := by unfold OFairR; infer_instance

/-- The cells of the obligation model, for fairness assumptions indexed by `Idx`. -/
def ModelR (Idx : Type) : Type 2 :=
  OSatR × OWitR × OForestR × MonoList (DiscreteO MEvent) × OFairR Idx

/-- Found in one step: the type of every proposition of a base with the model mentions it. -/
instance ModelR.instUCMRA {Idx : Type} : UCMRA (ModelR Idx) := by unfold ModelR; infer_instance

/-! ## The cells of the groups -/

/-- The map of states of the obligations. -/
@[instance_reducible] def OSatR.state : Component (GhostMapR OblId Bool OblMap) OSatR := by
  unfold OSatR; infer_instance

/-- The map of the names of each obligation's cells. -/
@[instance_reducible] def OSatR.names : Component (GhostMapR OblId OblNames OblMap) OSatR := by
  unfold OSatR; infer_instance

/-- The named bounds of the obligations. -/
@[instance_reducible] def OSatR.bound : Component (GenMap (Agree (DiscreteO Fuel))) OSatR := by
  unfold OSatR; infer_instance

/-- The named banks of the obligations. -/
@[instance_reducible] def OSatR.bank : Component (GenMap (Bank Fuel)) OSatR := by
  unfold OSatR; infer_instance

/-- The map of the names of each witness's credits. -/
@[instance_reducible] def OWitR.names : Component (GhostMapR OblId GName OblMap) OWitR :=
  Component.left

/-- The named credits of the witnesses. -/
@[instance_reducible] def OWitR.credits : Component (GenMap (BCred Fuel)) OWitR :=
  Component.right

/-- The map of children. -/
@[instance_reducible] def OForestR.kids :
    Component (GhostMapR Parent OblIds ParentMap) OForestR := by
  unfold OForestR; infer_instance

/-- The map of the status of the threads. -/
@[instance_reducible] def OForestR.status :
    Component (GhostMapR ThreadId ThreadStatus ThreadMap) OForestR := by
  unfold OForestR; infer_instance

/-- The map of the bills of the threads. -/
@[instance_reducible] def OForestR.bill :
    Component (GhostMapR ThreadId OblIds ThreadMap) OForestR := by
  unfold OForestR; infer_instance

section Fair
variable {Idx : Type}

/-- The cells of the witnesses for the credits of the fairness witnesses. -/
@[instance_reducible] def OFairR.wit : Component OWitR (OFairR Idx) := by
  unfold OFairR; infer_instance

/-- The map of records. -/
@[instance_reducible] def OFairR.record :
    Component (GhostMapR FairWitId (Idx × Nat) FairWitMap) (OFairR Idx) := by
  unfold OFairR; infer_instance

/-- The counts of the assumptions. -/
@[instance_reducible] def OFairR.counts : Component (Idx → MonoNat) (OFairR Idx) := by
  unfold OFairR; infer_instance

/-- The cells of the obligations. -/
@[instance_reducible] def ModelR.osat : Component OSatR (ModelR Idx) := by
  unfold ModelR; infer_instance

/-- The cells of the witnesses. -/
@[instance_reducible] def ModelR.wit : Component OWitR (ModelR Idx) := by
  unfold ModelR; infer_instance

/-- The cells of the forest. -/
@[instance_reducible] def ModelR.forest : Component OForestR (ModelR Idx) := by
  unfold ModelR; infer_instance

/-- The history of the model. -/
@[instance_reducible] def ModelR.history :
    Component (MonoList (DiscreteO MEvent)) (ModelR Idx) := by
  unfold ModelR; infer_instance

/-- The cells of the fairness witnesses. -/
@[instance_reducible] def ModelR.fair : Component (OFairR Idx) (ModelR Idx) := by
  unfold ModelR; infer_instance

end Fair

/-! ## The model in a base -/

/-- The base `B` holds the cells of the obligation model, for fairness assumptions indexed by
`Idx`. The base is of any universe, so that the factors of a product base are of theirs: the heap
is in `Type`. -/
class ModelIn (Idx : outParam Type) (B : Type v) [UCMRA B] extends Component (ModelR Idx) B

namespace ModelIn

/-- The cells of the model are a base. -/
instance refl {Idx : Type} : ModelIn Idx (ModelR Idx) where
  toComponent := Component.refl

/-- The cells of the model in the first factor of a product of bases. -/
instance left {Idx : Type} {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [ModelIn Idx B₁] :
    ModelIn Idx (B₁ × B₂) where
  toComponent := Component.left

/-- The cells of the model in the second factor of a product of bases. -/
instance right {Idx : Type} {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [ModelIn Idx B₂] :
    ModelIn Idx (B₁ × B₂) where
  toComponent := Component.right

variable {Idx : Type} {B : Type v} [UCMRA B] [ModelIn Idx B]

/-- The map of states of the obligations in the base. -/
@[instance_reducible] def oblState : Component (GhostMapR OblId Bool OblMap) B :=
  toComponent.comp (ModelR.osat.comp OSatR.state)

/-- The map of the names of each obligation's cells in the base. -/
@[instance_reducible] def oblNames : Component (GhostMapR OblId OblNames OblMap) B :=
  toComponent.comp (ModelR.osat.comp OSatR.names)

/-- The named bounds of the obligations in the base. -/
@[instance_reducible] def oblBound : Component (GenMap (Agree (DiscreteO Fuel))) B :=
  toComponent.comp (ModelR.osat.comp OSatR.bound)

/-- The named banks of the obligations in the base. -/
@[instance_reducible] def oblBank : Component (GenMap (Bank Fuel)) B :=
  toComponent.comp (ModelR.osat.comp OSatR.bank)

/-- The cells of the witnesses in the base. -/
@[instance_reducible] def wit : Component OWitR B :=
  toComponent.comp ModelR.wit

/-- The map of children of the forest in the base. -/
@[instance_reducible] def kids : Component (GhostMapR Parent OblIds ParentMap) B :=
  toComponent.comp (ModelR.forest.comp OForestR.kids)

/-- The map of the status of the threads in the base. -/
@[instance_reducible] def status : Component (GhostMapR ThreadId ThreadStatus ThreadMap) B :=
  toComponent.comp (ModelR.forest.comp OForestR.status)

/-- The map of the bills of the threads in the base. -/
@[instance_reducible] def bill : Component (GhostMapR ThreadId OblIds ThreadMap) B :=
  toComponent.comp (ModelR.forest.comp OForestR.bill)

/-- The history of the model in the base. -/
@[instance_reducible] def history : Component (MonoList (DiscreteO MEvent)) B :=
  toComponent.comp ModelR.history

/-- The cells of the witnesses for the credits of the fairness witnesses in the base. -/
@[instance_reducible] def fairWit : Component OWitR B :=
  toComponent.comp (ModelR.fair.comp OFairR.wit)

/-- The map of records of the fairness witnesses in the base. -/
@[instance_reducible] def record : Component (GhostMapR FairWitId (Idx × Nat) FairWitMap) B :=
  toComponent.comp (ModelR.fair.comp OFairR.record)

/-- The counts of the assumptions in the base. -/
@[instance_reducible] def counts : Component (Idx → MonoNat) B :=
  toComponent.comp (ModelR.fair.comp OFairR.counts)

end ModelIn

/-! ## The initial element -/

/-- The initial element of the cells of the model: the whole authority of every map, empty, of the
history, the one event `(n, ∅)`, and of the counts, zero; the named cells are empty. -/
def modelInit (Idx : Type) (n : Nat) : ModelR Idx :=
  ((ghostMapInit OblId OblMap, ghostMapInit OblId OblMap, unit, unit),
    (ghostMapInit OblId OblMap, unit),
    (ghostMapInit Parent ParentMap, ghostMapInit ThreadId ThreadMap,
      ghostMapInit ThreadId ThreadMap),
    MonoList.auth (.own 1) ([(n, ∅)].map DiscreteO.mk),
    ((ghostMapInit OblId OblMap, unit), ghostMapInit FairWitId FairWitMap,
      fun _ => MonoNat.auth (.own 1) (MaxNat.ofNat 0)))

/-- The initial element is valid: every authority is whole and alone. -/
theorem modelInit_valid (Idx : Type) (n : Nat) : ✓ modelInit Idx n :=
  ⟨⟨ghostMapAt_init_valid, ghostMapAt_init_valid, unit_valid, unit_valid⟩,
    ⟨ghostMapAt_init_valid, unit_valid⟩,
    ⟨ghostMapAt_init_valid, ghostMapAt_init_valid, ghostMapAt_init_valid⟩,
    monoListAt_init_valid _,
    ⟨⟨ghostMapAt_init_valid, unit_valid⟩, ghostMapAt_init_valid,
      fun _ => (MonoNat.auth_valid _)⟩⟩

section Init
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- Ownership of a pair at a component of a product is ownership of its two factors. -/
theorem ownOf_pair {M : Type v} [UCMRA M] {A₁ : Type v₁} {A₂ : Type v₂} [UCMRA A₁] [UCMRA A₂]
    {c : Component (A₁ × A₂) M} (a₁ : A₁) (a₂ : A₂) :
    ownOf c (a₁, a₂) ⊣⊢ ownOf (c.comp Component.left) a₁ ∗ ownOf (c.comp Component.right) a₂ := by
  have e : ((a₁, a₂) : A₁ × A₂) = (a₁, unit) • (unit, a₂) :=
    Prod.ext unit_right_id.symm unit_left_id.symm
  rw [e]
  exact ownOf_op

variable {Idx : Type} [ModelIn Idx B]

/-- Ownership of an element of the cells of the model is ownership of its groups. -/
theorem ownOf_modelR {M : Type v} [UCMRA M] {c : Component (ModelR Idx) M} (a : OSatR)
    (b : OWitR) (d : OForestR) (h : MonoList (DiscreteO MEvent)) (f : OFairR Idx) :
    ownOf c ((a, b, d, h, f) : ModelR Idx) ⊣⊢
      ownOf (c.comp ModelR.osat) a ∗ ownOf (c.comp ModelR.wit) b ∗
        ownOf (c.comp ModelR.forest) d ∗ ownOf (c.comp ModelR.history) h ∗
          ownOf (c.comp ModelR.fair) f :=
  (ownOf_pair (A₁ := OSatR) (A₂ := OWitR × OForestR × MonoList (DiscreteO MEvent) × OFairR Idx)
    (c := c) a (b, d, h, f)).trans <| sep_congr .rfl <|
  (ownOf_pair (A₁ := OWitR) (A₂ := OForestR × MonoList (DiscreteO MEvent) × OFairR Idx)
    _ _).trans <| sep_congr .rfl <|
  (ownOf_pair (A₁ := OForestR) (A₂ := MonoList (DiscreteO MEvent) × OFairR Idx) _ _).trans <|
    sep_congr .rfl (ownOf_pair (A₁ := MonoList (DiscreteO MEvent)) (A₂ := OFairR Idx) _ _)

/-- Ownership of an element of the cells of the obligations is ownership of its cells. -/
theorem ownOf_osatR {M : Type v} [UCMRA M] {c : Component OSatR M}
    (s : GhostMapR OblId Bool OblMap) (ns : GhostMapR OblId OblNames OblMap)
    (b : GenMap (Agree (DiscreteO Fuel))) (k : GenMap (Bank Fuel)) :
    ownOf c ((s, ns, b, k) : OSatR) ⊣⊢
      ownOf (c.comp OSatR.state) s ∗ ownOf (c.comp OSatR.names) ns ∗
        ownOf (c.comp OSatR.bound) b ∗ ownOf (c.comp OSatR.bank) k :=
  (ownOf_pair (A₁ := GhostMapR OblId Bool OblMap)
    (A₂ := GhostMapR OblId OblNames OblMap × GenMap (Agree (DiscreteO Fuel)) × GenMap (Bank Fuel))
    (c := c) s (ns, b, k)).trans <| sep_congr .rfl <|
  (ownOf_pair (A₁ := GhostMapR OblId OblNames OblMap)
    (A₂ := GenMap (Agree (DiscreteO Fuel)) × GenMap (Bank Fuel)) _ _).trans <|
    sep_congr .rfl (ownOf_pair (A₁ := GenMap (Agree (DiscreteO Fuel))) (A₂ := GenMap (Bank Fuel))
      _ _)

/-- Ownership of an element of the cells of the forest is ownership of its cells. -/
theorem ownOf_oforestR {M : Type v} [UCMRA M] {c : Component OForestR M}
    (k : GhostMapR Parent OblIds ParentMap) (s : GhostMapR ThreadId ThreadStatus ThreadMap)
    (b : GhostMapR ThreadId OblIds ThreadMap) :
    ownOf c ((k, s, b) : OForestR) ⊣⊢
      ownOf (c.comp OForestR.kids) k ∗ ownOf (c.comp OForestR.status) s ∗
        ownOf (c.comp OForestR.bill) b :=
  (ownOf_pair (A₁ := GhostMapR Parent OblIds ParentMap)
    (A₂ := GhostMapR ThreadId ThreadStatus ThreadMap × GhostMapR ThreadId OblIds ThreadMap)
    (c := c) k (s, b)).trans <| sep_congr .rfl <|
  ownOf_pair (A₁ := GhostMapR ThreadId ThreadStatus ThreadMap)
    (A₂ := GhostMapR ThreadId OblIds ThreadMap) _ _

/-- Ownership of an element of the cells of the fairness witnesses is ownership of its cells. -/
theorem ownOf_ofairR {M : Type v} [UCMRA M] {c : Component (OFairR Idx) M} (w : OWitR)
    (r : GhostMapR FairWitId (Idx × Nat) FairWitMap) (e : Idx → MonoNat) :
    ownOf c ((w, r, e) : OFairR Idx) ⊣⊢
      ownOf (c.comp OFairR.wit) w ∗ ownOf (c.comp OFairR.record) r ∗
        ownOf (c.comp OFairR.counts) e :=
  (ownOf_pair (A₁ := OWitR) (A₂ := GhostMapR FairWitId (Idx × Nat) FairWitMap × (Idx → MonoNat))
    (c := c) w (r, e)).trans <| sep_congr .rfl <|
  ownOf_pair (A₁ := GhostMapR FairWitId (Idx × Nat) FairWitMap) (A₂ := Idx → MonoNat) _ _

/-- The initial element gives the whole authority of every cell of the model: the maps empty, the
history the one event `(n, ∅)`, the counts zero. -/
theorem ownBaseIn_modelInit (n : Nat) :
    (ownBaseIn (modelInit Idx n) : iProp B GF) ⊢
      (ghostMapAuthAt ModelIn.oblState (.own 1) (∅ : OblMap Bool) ∗
        ghostMapAuthAt ModelIn.oblNames (.own 1) (∅ : OblMap OblNames)) ∗
      ghostMapAuthAt (ModelIn.wit.comp OWitR.names) (.own 1) (∅ : OblMap GName) ∗
      (ghostMapAuthAt ModelIn.kids (.own 1) (∅ : ParentMap OblIds) ∗
        ghostMapAuthAt ModelIn.status (.own 1) (∅ : ThreadMap ThreadStatus) ∗
        ghostMapAuthAt ModelIn.bill (.own 1) (∅ : ThreadMap OblIds)) ∗
      monoListAuthAt ModelIn.history (.own 1) [((n, ∅) : MEvent)] ∗
      (ghostMapAuthAt (ModelIn.fairWit.comp OWitR.names) (.own 1) (∅ : OblMap GName) ∗
        ghostMapAuthAt ModelIn.record (.own 1) (∅ : FairWitMap (Idx × Nat)) ∗
        ownOf (Component.base.comp ModelIn.counts)
          (fun _ => MonoNat.auth (.own 1) (MaxNat.ofNat 0) : Idx → MonoNat)) :=
  (ownOf_modelR _ _ _ _ _).1.trans <|
    sep_mono ((ownOf_osatR _ _ _ _).1.trans (sep_mono_right sep_elim_left)) <|
    sep_mono ((ownOf_pair (A₁ := GhostMapR OblId GName OblMap) (A₂ := GenMap (BCred Fuel))
      _ _).1.trans sep_elim_left) <|
    sep_mono (ownOf_oforestR _ _ _).1 <| sep_mono .rfl <|
    (ownOf_ofairR _ _ _).1.trans <| sep_mono_left <|
      (ownOf_pair (A₁ := GhostMapR OblId GName OblMap) (A₂ := GenMap (BCred Fuel))
        _ _).1.trans sep_elim_left

/-- The initial resources of a run in a base with the model: an element of the base, valid, whose
ownership gives the whole authority of every cell of the model (`ownBaseIn_modelInit`). A base
with other cells composes their initial elements with `modelInit`, as `exists_heap_init` does. -/
theorem exists_model_init (n : Nat) :
    ∃ b : B, ✓ b ∧ ((ownBase b : iProp B GF) ⊢
      (ghostMapAuthAt ModelIn.oblState (.own 1) (∅ : OblMap Bool) ∗
        ghostMapAuthAt ModelIn.oblNames (.own 1) (∅ : OblMap OblNames)) ∗
      ghostMapAuthAt (ModelIn.wit.comp OWitR.names) (.own 1) (∅ : OblMap GName) ∗
      (ghostMapAuthAt ModelIn.kids (.own 1) (∅ : ParentMap OblIds) ∗
        ghostMapAuthAt ModelIn.status (.own 1) (∅ : ThreadMap ThreadStatus) ∗
        ghostMapAuthAt ModelIn.bill (.own 1) (∅ : ThreadMap OblIds)) ∗
      monoListAuthAt ModelIn.history (.own 1) [((n, ∅) : MEvent)] ∗
      (ghostMapAuthAt (ModelIn.fairWit.comp OWitR.names) (.own 1) (∅ : OblMap GName) ∗
        ghostMapAuthAt ModelIn.record (.own 1) (∅ : FairWitMap (Idx × Nat)) ∗
        ownOf (Component.base.comp ModelIn.counts)
          (fun _ => MonoNat.auth (.own 1) (MaxNat.ofNat 0) : Idx → MonoNat))) :=
  ⟨ModelIn.toComponent.inj (modelInit Idx n),
    Component.valid_inj_iff.2 (modelInit_valid Idx n), ownBaseIn_modelInit n⟩

end Init

end Lantana.Model

end

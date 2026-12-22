/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Std.Namespaces
public import Lantana.Lib.MonoListAt
public import Lantana.Upstream.Base
public import Lantana.ProgramLogic.Configuration

/-! # The cells of the trace layer

The ghost state of the trace layer of a language `Expr State Event` is a component of the base,
`TraceR Expr State Event`, of three append-only lists:

* the history of configurations, whose entries (`HistEntry`) are a state, a thread pool and the
  events of the step into them (`Lantana/ProgramLogic/History.lean`);
* the registry, whose entries (`RegEntry`) are the markers of the checks of adequacy, the
  registered temporal formulas and the records of trace properties, each at the position at which
  it is registered (`Lantana/ProgramLogic/Registry.lean`);
* the base of the registry, a prefix of it owned in fractions.

The cells are fixed once per development and have no ghost name. A base `B` holds them when
`TraceIn Expr State Event B`, which instance search finds in a product of bases. Each cell is a
component of `B`, one declaration from `TraceIn.toComponent` (`TraceIn.history`, …), not an
instance: the registry and its base share an algebra. The laws of a cell are those of
`Lantana/Lib/MonoListAt.lean` at its component.

The level of a registered formula is an ordinal of `Ordinal.{0}`: an index of its own, unrelated
to the ranks of the propositions, along which temporal evidence is certified, so that a content
over formulas of unboundedly many levels still has a level.

The initial element `traceInit st` holds the whole authority of every cell: the history is the
one entry `st`, the registry and its base are empty; `ownBaseIn_traceInit` gives its cells.

## Main statements
`HistEntry`, `RegEntry`, `TraceR`, `TraceIn`, `traceInit_valid`, `ownBaseIn_traceInit`,
`exists_trace_init` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.Std ORA NoStepIndex
open Ordinals (Ordinal)

universe v v₁ v₂

/-! ## The types of the cells -/

/-- A history entry: a state, a thread pool and the events of the step into it. -/
abbrev HistEntry (Expr State Event : Type) := State × ThreadPool Expr × List Event

/-- An entry of the registry over the configurations `C`, at a level `s`: the order along which
temporal evidence is certified. -/
inductive RegEntry (C : Type) where
  /-- The marker of a check of the adequacy. -/
  | mark
  /-- A registered `alwaysI`: the level of its evidence, its namespace and its trace property. -/
  | always (s : Ordinal.{0}) (N : Namespace) (T : TrProp C)
  /-- A registered `untilI`: its level, its namespace, its obligation and the trace properties of
  its two sides. -/
  | until (s : Ordinal.{0}) (N : Namespace) (k : OblId) (T₁ T₂ : TrProp C)
  /-- A record of the trace property `T` at the level `s` from the position of the entry. -/
  | record (s : Ordinal.{0}) (T : TrProp C)
  deriving Inhabited

/-! ## The algebra of the cells -/

/-- The cells of the trace layer of the language `Expr State Event`: the history of
configurations, the registry, and the base of the registry. -/
def TraceR (Expr State Event : Type) : Type 1 :=
  MonoList (DiscreteO (HistEntry Expr State Event)) ×
    MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))) ×
    MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event)))

/-- Found in one step. -/
instance TraceR.instUCMRA {Expr State Event : Type} : UCMRA (TraceR Expr State Event) := by
  unfold TraceR; infer_instance

/-! The registry and its base share an algebra, so their factors are named: instance search would
find the last factor for both. -/

section Group
variable {Expr State Event : Type}

/-- The history of configurations. -/
@[instance_reducible] def TraceR.history :
    Component (MonoList (DiscreteO (HistEntry Expr State Event))) (TraceR Expr State Event) := by
  unfold TraceR; exact Component.left

/-- The registry. -/
@[instance_reducible] def TraceR.registry :
    Component (MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))))
      (TraceR Expr State Event) := by
  unfold TraceR
  exact Component.comp (B := MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))) ×
    MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event)))) Component.right
    Component.left

/-- The base of the registry. -/
@[instance_reducible] def TraceR.registryBase :
    Component (MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))))
      (TraceR Expr State Event) := by
  unfold TraceR
  exact Component.comp (B := MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))) ×
    MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event)))) Component.right
    Component.right

end Group

/-! ## The trace layer in a base -/

/-- The base `B` holds the cells of the trace layer of the language `Expr State Event`. The
language is an output parameter: a base holds the trace of one language, and the propositions of
the registry's base mention none of its types. The base is of any universe, so that the factors
of a product base are of theirs. -/
class TraceIn (Expr State Event : outParam Type) (B : Type v) [UCMRA B]
    extends Component (TraceR Expr State Event) B

namespace TraceIn

/-- The cells of the trace layer are a base. -/
instance refl {Expr State Event : Type} : TraceIn Expr State Event (TraceR Expr State Event) where
  toComponent := Component.refl

/-- The cells of the trace layer in the first factor of a product of bases. -/
instance left {Expr State Event : Type} {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂]
    [TraceIn Expr State Event B₁] : TraceIn Expr State Event (B₁ × B₂) where
  toComponent := Component.left

/-- The cells of the trace layer in the second factor of a product of bases. -/
instance right {Expr State Event : Type} {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂]
    [TraceIn Expr State Event B₂] : TraceIn Expr State Event (B₁ × B₂) where
  toComponent := Component.right

variable {Expr State Event : Type} {B : Type v} [UCMRA B] [TraceIn Expr State Event B]

/-- The history of configurations in the base. -/
@[instance_reducible] def history :
    Component (MonoList (DiscreteO (HistEntry Expr State Event))) B :=
  toComponent.comp TraceR.history

/-- The registry in the base. -/
@[instance_reducible] def registry :
    Component (MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event)))) B :=
  toComponent.comp TraceR.registry

/-- The base of the registry in the base. -/
@[instance_reducible] def registryBase :
    Component (MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event)))) B :=
  toComponent.comp TraceR.registryBase

end TraceIn

/-! ## The initial element -/

section Init
variable {Expr State Event : Type}

/-- The initial element of the cells of the trace layer: the whole authority of the history, the
one entry `st`, and of the registry and its base, both empty. -/
def traceInit (st : HistEntry Expr State Event) : TraceR Expr State Event :=
  (MonoList.auth (.own 1) ([st].map DiscreteO.mk),
    MonoList.auth (.own 1)
      (([] : List (Nat × RegEntry (EventCfg Expr State Event))).map DiscreteO.mk),
    MonoList.auth (.own 1)
      (([] : List (Nat × RegEntry (EventCfg Expr State Event))).map DiscreteO.mk))

/-- The initial element is valid: every authority is whole and alone. -/
theorem traceInit_valid (st : HistEntry Expr State Event) : ✓ traceInit st :=
  ⟨monoListAt_init_valid _, monoListAt_init_valid _, monoListAt_init_valid _⟩

/-- Ownership of an element of the cells of the trace layer is ownership of its cells. -/
theorem ownOf_traceR {M : Type v} [UCMRA M] {c : Component (TraceR Expr State Event) M}
    (h : MonoList (DiscreteO (HistEntry Expr State Event)))
    (r b : MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event)))) :
    ownOf c ((h, r, b) : TraceR Expr State Event) ⊣⊢
      ownOf (c.comp TraceR.history) h ∗ ownOf (c.comp TraceR.registry) r ∗
        ownOf (c.comp TraceR.registryBase) b :=
  (ownOf_pair (A₁ := MonoList (DiscreteO (HistEntry Expr State Event)))
    (A₂ := MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))) ×
      MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))))
    (c := c) h (r, b)).trans <| sep_congr .rfl <|
  ownOf_pair (A₁ := MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))))
    (A₂ := MonoList (DiscreteO (Nat × RegEntry (EventCfg Expr State Event))))
    (c := c.comp Component.right) r b

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  [TraceIn Expr State Event B]

/-- The initial element gives the whole authority of every cell of the trace layer: the history
the one entry `st`, the registry and its base empty. -/
theorem ownBaseIn_traceInit (st : HistEntry Expr State Event) :
    (ownBaseIn (traceInit st) : iProp B GF) ⊢
      monoListAuthAt TraceIn.history (.own 1) [st] ∗
      monoListAuthAt TraceIn.registry (.own 1)
        ([] : List (Nat × RegEntry (EventCfg Expr State Event))) ∗
      monoListAuthAt TraceIn.registryBase (.own 1)
        ([] : List (Nat × RegEntry (EventCfg Expr State Event))) :=
  (ownOf_traceR _ _ _).1

/-- The initial resources of the trace layer in a base: an element of the base, valid, whose
ownership gives the whole authority of every cell of the trace layer (`ownBaseIn_traceInit`). A
base with other cells composes their initial elements with `traceInit`. -/
theorem exists_trace_init (st : HistEntry Expr State Event) :
    ∃ b : B, ✓ b ∧ ((ownBase b : iProp B GF) ⊢
      monoListAuthAt TraceIn.history (.own 1) [st] ∗
      monoListAuthAt TraceIn.registry (.own 1)
        ([] : List (Nat × RegEntry (EventCfg Expr State Event))) ∗
      monoListAuthAt TraceIn.registryBase (.own 1)
        ([] : List (Nat × RegEntry (EventCfg Expr State Event)))) :=
  ⟨TraceIn.toComponent.inj (traceInit st),
    Component.valid_inj_iff.2 (traceInit_valid st), ownBaseIn_traceInit st⟩

end Init

end Lantana

end

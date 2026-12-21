-- Cut down: the rank instances of the history (`histAuth`, `histEvent`, `histLb`) are in
-- `Lantana/ProgramLogic/History.lean`, those of the registry (`regAuth`, `regLb`, `regIdx`,
-- `regBase`) in `Lantana/ProgramLogic/Registry.lean`; those of the predicates of the interface,
-- `Obl.variant_hasRank` included, beside each predicate in
-- `Lantana/ProgramLogic/Obligations/Defs.lean`; `Fair.countsOn_hasRank` and `embedFuels_hasRank`
-- beside their definitions in `Lantana/ProgramLogic/Obligations/Witness.lean`. `Obl.fits_inv`
-- is gone: the invariant has a rank (`Obl.inv_hasRank`), and its fitting is that of the rank.
-- What is left: `mupd_sep_homomorphism` (a law of the masked model update) and the classes at a
-- world.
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

/-! ## Ranks of the derived predicates

The propositions of the tower are discrete, so the model update is also a homomorphism of
separating conjunctions (`mupd_sep_homomorphism`). -/

section Derived

open Iris.BI
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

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

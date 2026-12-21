/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Lantana.Upstream.FUpd
public import NoStepIndex.Model.Inv.Ordinals

/-! # The propositions of Lantana

The package's propositions (`NoStepIndex/IProp.lean`) at universes shifted by two: the base is in
`Type 2`, the ghost state in `Type 3`, and the ranks are the ordinals `Ordinal.{2}`, one universe
above the base, as the package's `Ordinal.{0}` are above its base in `Type`. The base is in
`Type 2` because it holds fuel: the fuel of an obligation is an ordinal one universe above the
layers (`Fuel = Ordinal.{1}`, `Lantana/Prelude/Ordinal.lean`), since the supremum that interprets
`▽` ranges over the measures and the layers, both in `Type 1`; the algebras of fuel
(`Bank Fuel`, `BCred Fuel`, `Agree (DiscreteO Fuel)`) are then in `Type 2`. An algebra of a
smaller universe is a component of the base with no lift. The file imports the model only, so
that `Lib/` reaches no module of the program logic.

Iris-Lean states laws of its own masked update under fourteen names of the package's, in the
namespace `Iris`, which Lantana's files open beside `NoStepIndex`: a bare name would be ambiguous
under `iapply` and `imod`. Inside the namespace `Lantana` these names are the package's.

## Main statements
`iProp` -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex
open Ordinals (Ordinal)

/-- The propositions of Lantana: those of the tower at the ordinal ranks `Ordinal.{2}`, over the
base `B` in `Type 2` and the ghost state `GF` in `Type 3`. -/
abbrev iProp (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3) [∀ X, UCMRA (GF X)] : Type 3 :=
  NoStepIndex.IProp Ordinal.{2} B GF

export NoStepIndex (fupd_and fupd_elim fupd_forall fupd_frame_left fupd_frame_right fupd_intro
  fupd_mask_frame_right fupd_mask_intro fupd_mask_mono fupd_mono fupd_or fupd_sep fupd_trans
  fupd_wand_right)

end Lantana

end

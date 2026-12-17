/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.World
public import Lantana.BaseLogic.Ranks.Floor
public import Lantana.BaseLogic.Ranks.Logic
public import Lantana.BaseLogic.Ranks.Ghost
public import Lantana.BaseLogic.Ranks.Invariants
public import Lantana.BaseLogic.Ranks.Obligations
public import Lantana.BaseLogic.Ranks.ClosedWorld
public import Lantana.BaseLogic.Ranks.AtWorld

/-! # The base logic in the tower

The entry of the rank files of the base logic: the world signatures, their propositions and
their ranks, the ordinals (`World`); the floor (`Floor`); the tower as a model of the logic of
`Lantana.BaseLogic.Logic` with the invariant state of a world (`Logic`); the ranks of the
assertions of the ghost libraries, of invariants and of the obligation model (`Ghost`,
`Invariants`, `Obligations`); closed worlds (`ClosedWorld`); and the classes of the base logic
at a world (`AtWorld`). The common part has its own entry, `Lantana.BaseLogic`.
See `docs/program-logic.md`, §2.2. -/

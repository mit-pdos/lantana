/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Res
public import Lantana.BaseLogic.Logic
public import Lantana.BaseLogic.Ghost.Own
public import Lantana.BaseLogic.Ghost.GhostVar
public import Lantana.BaseLogic.Ghost.GhostMap
public import Lantana.BaseLogic.Ghost.MonoNat
public import Lantana.BaseLogic.Ghost.MonoZ
public import Lantana.BaseLogic.Ghost.MonoList
public import Lantana.BaseLogic.Ghost.GenHeap
public import Lantana.BaseLogic.CoPset
public import Lantana.BaseLogic.FUpd
public import Lantana.BaseLogic.Invariants
public import Lantana.BaseLogic.CInvariants
public import Lantana.BaseLogic.InvHeap
public import Lantana.BaseLogic.BigOp
public import Lantana.BaseLogic.LockLevel
public import Lantana.BaseLogic.Obligations
public import Lantana.BaseLogic.Flat

/-! # The base logic: ghost state, the fancy update, invariants and the obligation model

Stated over the interface of the logic. The rank files, which need the tower, have their own
entry, `Lantana.BaseLogic.Ranks`, so that a module over the interface may import this one. -/

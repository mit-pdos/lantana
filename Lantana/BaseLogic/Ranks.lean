/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.CInvariants
public import Lantana.BaseLogic.Ranks.ClosedWorld
public import Lantana.BaseLogic.Ranks.Ghost.Lib.GenHeap
public import Lantana.BaseLogic.Ranks.Ghost.Lib.GhostMap
public import Lantana.BaseLogic.Ranks.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ranks.Ghost.Lib.MonoList
public import Lantana.BaseLogic.Ranks.Ghost.Lib.MonoNat
public import Lantana.BaseLogic.Ranks.Ghost.Lib.MonoZ
public import Lantana.BaseLogic.Ranks.Ghost.Own
public import Lantana.BaseLogic.Ranks.GhostMapP
public import Lantana.BaseLogic.Ranks.IProp
public import Lantana.BaseLogic.Ranks.InvHeap
public import Lantana.BaseLogic.Ranks.Level
public import Lantana.BaseLogic.Ranks.LockLevel
public import Lantana.BaseLogic.Ranks.Logic
public import Lantana.BaseLogic.Ranks.Mask.CoPset
public import Lantana.BaseLogic.Ranks.Mask.FUpd
public import Lantana.BaseLogic.Ranks.Mask.Invariants
public import Lantana.BaseLogic.Ranks.Model.MUpd
public import Lantana.BaseLogic.Ranks.Model.ModelHistory
public import Lantana.BaseLogic.Ranks.Model.OFair
public import Lantana.BaseLogic.Ranks.Model.OForest
public import Lantana.BaseLogic.Ranks.Model.OInv
public import Lantana.BaseLogic.Ranks.Model.OPreds
public import Lantana.BaseLogic.Ranks.Model.OPredsBase
public import Lantana.BaseLogic.Ranks.Model.OSat
public import Lantana.BaseLogic.Ranks.Model.OWit
public import Lantana.BaseLogic.Ranks.MonoListP
public import Lantana.BaseLogic.Ranks.Names
public import Lantana.BaseLogic.Ranks.OrdinalRank
public import Lantana.BaseLogic.Ranks.AtWorld

/-! # The base logic in the tower

The tower of worlds as a model of the logic of `Lantana.BaseLogic.Logic` (`Lantana.Tower`), with
its world signatures and propositions (`WorldSig`, `IProp`), the ranks of a world, which are the
ordinals (`OrdinalRank`), the invariant decoder (`InvGS`), the native storage of a body of a rank
(`Stored.native`), the ranks of the assertions of the base logic (`HasRank` instances), the names
and labels of a world (`Names`), closed worlds (`ClosedWorld`), and the classes of the base logic
at a world (`AtWorld`). -/

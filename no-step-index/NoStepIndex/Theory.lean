-- The base, which uses neither foundation: fixed points, the logic of predicates on a resource
-- algebra, invariants over an abstract registry, the algebra of the heap, coinduction up to a
-- closure, the judgment
import NoStepIndex.Model.Order.Lattice
import NoStepIndex.Model.Order.BIFix
import NoStepIndex.Model.Logic.Pred
import NoStepIndex.Model.Logic.BI
import NoStepIndex.Model.Logic.Own
import NoStepIndex.Model.Inv.Registry
import NoStepIndex.Model.Inv.NSet
import NoStepIndex.Model.Inv.WSat
import NoStepIndex.Model.Inv.FUpd
import NoStepIndex.Model.Inv.Invariants
import NoStepIndex.Model.Inv.Soundness
import NoStepIndex.Model.Inv.WorldOrder
import NoStepIndex.Model.Inv.Cell
import NoStepIndex.Model.Inv.Slots
import NoStepIndex.Model.Inv.Flat
import NoStepIndex.Model.Heap.HeapCam
import NoStepIndex.Model.Heap.Heap
import NoStepIndex.ProgramLogic.Coinduction.GPaco
import NoStepIndex.ProgramLogic.Coinduction.Simulation
import NoStepIndex.ProgramLogic.Judgment.Core
import NoStepIndex.ProgramLogic.Judgment.Iface
import NoStepIndex.ProgramLogic.Judgment.CallSpec
import NoStepIndex.ProgramLogic.Judgment.Closure
import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
import NoStepIndex.ProgramLogic.Judgment.Judgment
import NoStepIndex.ProgramLogic.Judgment.World
import NoStepIndex.ProgramLogic.Judgment.Call
import NoStepIndex.ProgramLogic.Judgment.Adequacy
import NoStepIndex.ProgramLogic.Judgment.Total.Adequacy
-- Stratification: the tower of worlds, fitting, rank inference, the floor; ghost state, labels
-- and saved propositions; invariants and the heap in the tower; the judgment in the tower
import NoStepIndex.Model.Tower.Rank
import NoStepIndex.Model.Tower.World
import NoStepIndex.Model.Tower.IProp
import NoStepIndex.Model.Tower.Fits
import NoStepIndex.Model.Tower.HasRank
import NoStepIndex.Model.Tower.Floor
import NoStepIndex.Model.Tower.FitsFix
import NoStepIndex.Model.Ghost.Own
import NoStepIndex.Model.Ghost.In
import NoStepIndex.Model.Ghost.Base
import NoStepIndex.Model.Ghost.Named
import NoStepIndex.Model.Ghost.Labels
import NoStepIndex.Model.Ghost.Saved
import NoStepIndex.Model.InvTower.Registry
import NoStepIndex.Model.InvTower.Below
import NoStepIndex.Model.InvTower.Invariants
import NoStepIndex.Model.InvTower.WorldOrder
import NoStepIndex.Model.Heap.HeapTower
import NoStepIndex.ProgramLogic.Ranks.WeakestPre
import NoStepIndex.ProgramLogic.Ranks.Adequacy
-- Consistent knowledge: what is known, at a cut, its characterization, in the logic, the
-- monotone case and a measure; the closing theorem; claims, their positions, replacement
import NoStepIndex.Model.Knowledge.Knowledge
import NoStepIndex.Model.Knowledge.Robust
import NoStepIndex.Model.Knowledge.Cut
import NoStepIndex.Model.Knowledge.BIKnowledge
import NoStepIndex.Model.Knowledge.Monotone
import NoStepIndex.Model.Knowledge.Measure
import NoStepIndex.ProgramLogic.Coinduction.Closing
import NoStepIndex.ProgramLogic.Knowledge.Claims
import NoStepIndex.ProgramLogic.Knowledge.ClaimsTotal
import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.ProgramLogic.Knowledge.Replacement
-- The combination: what is known is stored at the rank it speaks of; claims in the tower
import NoStepIndex.Model.Combined.Support
import NoStepIndex.ProgramLogic.Combined.Claims
-- The formula language: fragments, formulas and levels, codes, the connectives, binder codes,
-- invariants and their handles, the level above, replacement for codes
import NoStepIndex.ProgramLogic.Formula.Formula
import NoStepIndex.ProgramLogic.Formula.Code
import NoStepIndex.ProgramLogic.Formula.Logic
import NoStepIndex.ProgramLogic.Formula.Binders
import NoStepIndex.ProgramLogic.Formula.Invariants
import NoStepIndex.ProgramLogic.Formula.Import
import NoStepIndex.ProgramLogic.Formula.Replacement
-- The instance: HeapLang, its laws, contexts, tactics and adequacy
import NoStepIndex.HeapLang.Basic
import NoStepIndex.HeapLang.Laws
import NoStepIndex.HeapLang.Reshape
import NoStepIndex.HeapLang.Exec
import NoStepIndex.HeapLang.Total
import NoStepIndex.HeapLang.Tactics
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

/-! # The theory

Every module of `Model/`, `ProgramLogic/` and `HeapLang/`, in the order of
`docs/two-foundations.md`: the base, which uses neither foundation; stratification (§2);
consistent knowledge (§3); their combination (§4); the formula language above it (§5); and the
instance, HeapLang. Each of the first five groups holds the modules that use its foundation, as
`scripts/check-layers.py` computes it (rule R6), so a directory may be split between them.
`lake build NoStepIndex.Theory` builds the theory without the examples.
-/

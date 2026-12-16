module

-- The base, which uses neither foundation: fixed points, the logic of predicates on a resource
-- algebra, invariants over an abstract registry, the algebra of the heap, coinduction up to a
-- closure, the judgment
public import NoStepIndex.Model.Order.Lattice
public import NoStepIndex.Model.Logic.Pred
public import NoStepIndex.Model.Logic.BI
public import NoStepIndex.Model.Logic.Own
public import NoStepIndex.Model.Inv.NSet
public import NoStepIndex.Model.Inv.Registry
public import NoStepIndex.Model.Inv.WSat
public import NoStepIndex.Model.Inv.FUpd
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Soundness
public import NoStepIndex.Model.Inv.WorldOrder
public import NoStepIndex.Model.Inv.Cell
public import NoStepIndex.Model.Inv.Slots
public import NoStepIndex.Model.Inv.Flat
public import NoStepIndex.Model.Heap.HeapCam
public import NoStepIndex.Model.Heap.Heap
public import NoStepIndex.ProgramLogic.Coinduction.GPaco
public import NoStepIndex.ProgramLogic.Judgment.Core
public import NoStepIndex.ProgramLogic.Judgment.CallSpec
public import NoStepIndex.ProgramLogic.Judgment.Closure
public import NoStepIndex.ProgramLogic.Judgment.TotalJudgment
public import NoStepIndex.ProgramLogic.Judgment.Judgment
public import NoStepIndex.ProgramLogic.Judgment.World
public import NoStepIndex.ProgramLogic.Judgment.Call
public import NoStepIndex.ProgramLogic.Judgment.Link
public import NoStepIndex.ProgramLogic.Judgment.Adequacy
public import NoStepIndex.ProgramLogic.Judgment.TotalAdequacy
-- Stratification: the tower of worlds, fitting, rank inference, the floor; ghost state, labels
-- and saved propositions; invariants and the heap in the tower; the judgment in the tower
public import NoStepIndex.Model.Tower.Rank
public import NoStepIndex.Model.Tower.World
public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Tower.HasRank
public import NoStepIndex.Model.Tower.Floor
public import NoStepIndex.Model.Tower.FitsFix
public import NoStepIndex.Model.Ghost.In
public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.Ghost.Named
public import NoStepIndex.Model.Ghost.Labels
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.Model.InvTower.Registry
public import NoStepIndex.Model.InvTower.Below
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.InvTower.WorldOrder
public import NoStepIndex.Model.Heap.HeapTower
public import NoStepIndex.ProgramLogic.Ranks.WeakestPre
-- Consistent knowledge: what is known, at a cut, its characterization, in the logic, the
-- monotone case and a measure; claims and their closing, their positions, replacement
public import NoStepIndex.Model.Knowledge.Knowledge
public import NoStepIndex.Model.Knowledge.Robust
public import NoStepIndex.Model.Knowledge.Strata
public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.Model.Knowledge.Monotone
public import NoStepIndex.Model.Knowledge.Measure
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.ProgramLogic.Knowledge.ClaimsTotal
public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.ProgramLogic.Knowledge.Replacement
-- The combination: what is known is stored at the rank it speaks of; claims in the tower
public import NoStepIndex.Model.Combined.Support
public import NoStepIndex.ProgramLogic.Combined.AtLevel
-- The formula language: fragments, formulas and levels, codes, the connectives, binder codes,
-- invariants and their handles, the level above
public import NoStepIndex.ProgramLogic.Formula.Syntax
public import NoStepIndex.ProgramLogic.Formula.Formula
public import NoStepIndex.ProgramLogic.Formula.Code
public import NoStepIndex.ProgramLogic.Formula.Logic
public import NoStepIndex.ProgramLogic.Formula.Binders
public import NoStepIndex.ProgramLogic.Formula.Invariants
public import NoStepIndex.ProgramLogic.Formula.Import
-- The instance: HeapLang, its laws, contexts, tactics and adequacy
public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.HeapLang.Laws
public import NoStepIndex.HeapLang.Reshape
public import NoStepIndex.HeapLang.Total
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy

/-! # The theory

Every module of `Model/`, `ProgramLogic/` and `HeapLang/`, in the order of
`docs/two-foundations.md`: the base, which uses neither foundation; stratification (§2);
consistent knowledge (§3); their combination (§4); the formula language above it (§5); and the
instance, HeapLang. Each of the first five groups holds the modules that use its foundation, as
`scripts/check-layers.py` computes it (rule R6), so a directory may be split between them.
`lake build NoStepIndex.Theory` builds the theory without the examples.
-/


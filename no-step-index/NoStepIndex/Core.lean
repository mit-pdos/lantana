-- The base, which uses neither foundation: fixed points, the logic of predicates on a resource
-- algebra and the predicates of a knowledge that move along a polarity, invariants over an abstract
-- registry, the algebra of the heap, coinduction up to a closure, the weakest precondition
import NoStepIndex.Model.Order.Lattice
import NoStepIndex.Model.Logic.Pred
import NoStepIndex.Model.Logic.BI
import NoStepIndex.Model.Logic.Own
import NoStepIndex.Model.Logic.Polarity
import NoStepIndex.Model.Inv.NSet
import NoStepIndex.Model.Inv.Registry
import NoStepIndex.Model.Inv.WSat
import NoStepIndex.Model.Inv.FUpd
import NoStepIndex.Model.Inv.Invariants
import NoStepIndex.Model.Inv.Soundness
import NoStepIndex.Model.Inv.FUpdLe
import NoStepIndex.Model.Inv.Cell
import NoStepIndex.Model.Inv.Cells
import NoStepIndex.Model.Inv.Flat
import NoStepIndex.Model.Heap.HeapCam
import NoStepIndex.Model.Heap.Heap
import NoStepIndex.ProgramLogic.Coinduction.GPaco
import NoStepIndex.ProgramLogic.WeakestPre.Core
import NoStepIndex.ProgramLogic.WeakestPre.CallSpec
import NoStepIndex.ProgramLogic.WeakestPre.Step
import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
import NoStepIndex.ProgramLogic.WeakestPre.FUpdLe
import NoStepIndex.ProgramLogic.WeakestPre.Call
import NoStepIndex.ProgramLogic.WeakestPre.Link
import NoStepIndex.ProgramLogic.WeakestPre.Adequacy
import NoStepIndex.ProgramLogic.WeakestPre.TotalAdequacy
-- Stratification: the tower of worlds, fitting, rank inference, the floor; ghost state, labels
-- and saved propositions; invariants, the heap and the weakest precondition in the tower
import NoStepIndex.Model.Tower.Rank
import NoStepIndex.Model.Tower.World
import NoStepIndex.Model.Tower.Fits
import NoStepIndex.Model.Tower.HasRank
import NoStepIndex.Model.Tower.Floor
import NoStepIndex.Model.Tower.FitsFix
import NoStepIndex.Model.Ghost.In
import NoStepIndex.Model.Ghost.Base
import NoStepIndex.Model.Ghost.Named
import NoStepIndex.Model.Ghost.Labels
import NoStepIndex.Model.Ghost.Saved
import NoStepIndex.Model.InvTower.Registry
import NoStepIndex.Model.InvTower.Below
import NoStepIndex.Model.InvTower.Invariants
import NoStepIndex.Model.InvTower.FUpdLe
import NoStepIndex.Model.Heap.HeapTower
import NoStepIndex.ProgramLogic.Ranks.WeakestPre
-- Consistent knowledge: what is known, at a cut, its characterization, in the logic, the
-- monotone case and a measure; claims and their closing, their positions, replacement at a family
-- of claims
import NoStepIndex.Model.Knowledge.Knowledge
import NoStepIndex.Model.Knowledge.Robust
import NoStepIndex.Model.Knowledge.Strata
import NoStepIndex.Model.Knowledge.Cut
import NoStepIndex.Model.Knowledge.BIKnowledge
import NoStepIndex.Model.Knowledge.Monotone
import NoStepIndex.Model.Knowledge.Measure
import NoStepIndex.ProgramLogic.Knowledge.Claims
import NoStepIndex.ProgramLogic.Knowledge.TotalClaims
import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.ProgramLogic.Knowledge.Replacement
-- The combination: what is known is stored at the rank it speaks of; claims in the tower
import NoStepIndex.Model.Combined.KnownFits
import NoStepIndex.ProgramLogic.Combined.AtRank
-- The formula layer, with no language: fragments, formulas and their reading at a level, mask
-- maps, validities, theories and the one knowledge of a theory, one fragment alone, codes, the
-- connectives, type codes, invariants and the fragment of their handles, replacement at the
-- claims of one fragment, the level above
import NoStepIndex.Model.Formula.Syntax
import NoStepIndex.Model.Formula.Masks
import NoStepIndex.Model.Formula.Theory
import NoStepIndex.Model.Formula.Single
import NoStepIndex.Model.Formula.Code
import NoStepIndex.Model.Formula.Connectives
import NoStepIndex.Model.Formula.Binders
import NoStepIndex.Model.Formula.Invariants
import NoStepIndex.Model.Formula.Replacement
import NoStepIndex.Model.Formula.Above
-- The stored masked updates, a library of claims with no language
import NoStepIndex.Model.Formula.Update
-- The calls, the library of the claims about programs: its validity and rules, the calls alone as
-- a family of claims, replacement at the calls, the import of the call claims of a lower level
import NoStepIndex.ProgramLogic.Formula.Calls
import NoStepIndex.ProgramLogic.Formula.CallsView
import NoStepIndex.ProgramLogic.Formula.Replacement
import NoStepIndex.ProgramLogic.Formula.Import
-- The instance: HeapLang, its laws, contexts, tactics and adequacy
import NoStepIndex.HeapLang.Basic
import NoStepIndex.HeapLang.Laws
import NoStepIndex.HeapLang.Reshape
import NoStepIndex.HeapLang.Total
import NoStepIndex.HeapLang.Tactics
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

/-! # The core

The modules of `Model/`, `ProgramLogic/` and `HeapLang/`, in the order of
`docs/two-foundations.md`: the base, which uses neither foundation; stratification (§2);
consistent knowledge (§3); their combination (§4); above it (§5), the formula layer, the stored
updates and the calls; and the instance, HeapLang. Each group before the instance holds modules
that use its foundation, as `scripts/check-layers.py` computes it (rule R6): the base neither,
the next two one each, and the others both, so a directory may be split between groups.
`lake build NoStepIndex.Core` builds the core without the examples.
-/

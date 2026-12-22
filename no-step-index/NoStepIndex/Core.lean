module

-- The base, which uses neither foundation: order, the logic, polarities
public import NoStepIndex.Prelude.Iris
public import NoStepIndex.Model.Order.Lattice
public import NoStepIndex.Model.Order.GPaco
public import NoStepIndex.Model.Logic.Pred
public import NoStepIndex.Model.Logic.BI
public import NoStepIndex.Model.Logic.Own
public import NoStepIndex.Extensions.Model.Knowledge.Polarity
-- Stratification: the tower, ghost state, invariants, the ordinals, the weakest preconditions
public import NoStepIndex.Model.Tower.Rank
public import NoStepIndex.Model.Tower.World
public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Tower.HasRank
public import NoStepIndex.Extensions.Model.Tower.Floor
public import NoStepIndex.Model.Tower.FitsFix
public import NoStepIndex.Model.Ghost.In
public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.Ghost.Named
public import NoStepIndex.Model.Ghost.Labels
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.Model.Inv.Bound
public import NoStepIndex.ProofMode.Namespaces
public import NoStepIndex.Model.Inv.Cells
public import NoStepIndex.Model.Inv.WSat
public import NoStepIndex.Model.Inv.FUpd
public import NoStepIndex.Model.Inv.Fits
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.FUpdLe
public import NoStepIndex.Model.Inv.Soundness
public import NoStepIndex.Model.Inv.Limits
public import NoStepIndex.Model.Inv.Ordinals
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.IProp
public import NoStepIndex.ProgramLogic.WeakestPre.Core
public import NoStepIndex.ProgramLogic.WeakestPre.CallSpec
public import NoStepIndex.ProgramLogic.WeakestPre.Step
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
public import NoStepIndex.ProofMode.Cofix
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation
public import NoStepIndex.ProgramLogic.WeakestPre.Call
public import NoStepIndex.Extensions.ProgramLogic.WeakestPre.Exact
public import NoStepIndex.Extensions.ProgramLogic.WeakestPre.Link
public import NoStepIndex.ProgramLogic.WeakestPre.Adequacy
public import NoStepIndex.ProgramLogic.WeakestPre.TotalAdequacy
public import NoStepIndex.ProgramLogic.WeakestPre.Fits
-- Consistent knowledge
public import NoStepIndex.Model.Knowledge.Knowledge
public import NoStepIndex.Extensions.Model.Knowledge.Robust
public import NoStepIndex.Extensions.Model.Knowledge.Strata
public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.Extensions.Model.Knowledge.Retained
public import NoStepIndex.Extensions.Model.Knowledge.Monotone
public import NoStepIndex.Model.Knowledge.Measure
-- The combination: what is known in the tower, the claims about programs
public import NoStepIndex.Model.Combined.KnownFits
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.ProgramLogic.Knowledge.TotalClaims
public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.Extensions.ProgramLogic.Knowledge.Replacement
public import NoStepIndex.ProgramLogic.Knowledge.AtRank
public import NoStepIndex.Extensions.ProgramLogic.Knowledge.Guarded
public import NoStepIndex.Extensions.ProgramLogic.Knowledge.Retained
-- The formula layer, with no language
public import NoStepIndex.Model.Formula.Syntax
public import NoStepIndex.Model.Formula.Theory
public import NoStepIndex.Model.Formula.Single
public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.Model.Formula.Connectives
public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Meaning
public import NoStepIndex.ProofMode.CodeNotation
public import NoStepIndex.ProofMode.Codes
public import NoStepIndex.Extensions.Model.Formula.Replacement
public import NoStepIndex.Extensions.Model.Formula.Above
public import NoStepIndex.Model.Formula.Updates
-- The weakest preconditions of a level, the calls and the total calls
public import NoStepIndex.ProgramLogic.Formula.WeakestPre
public import NoStepIndex.ProgramLogic.Formula.Calls
public import NoStepIndex.ProgramLogic.Formula.TotalCalls
public import NoStepIndex.ProgramLogic.Formula.CallsAlone
public import NoStepIndex.Extensions.ProgramLogic.Formula.Replacement
public import NoStepIndex.Extensions.ProgramLogic.Formula.Import
-- The libraries on the theory: the heap, Iris's ghost state in the base
public import NoStepIndex.Lib.Heap.Heap
public import NoStepIndex.Lib.Token
public import NoStepIndex.Lib.GhostVar
public import NoStepIndex.Lib.GhostMap
public import NoStepIndex.Lib.MonoNat
-- The instance: HeapLang, the interface of a signature, the verified libraries
public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.HeapLang.Array
public import NoStepIndex.HeapLang.Laws
public import NoStepIndex.HeapLang.Total
public import NoStepIndex.HeapLang.TacticLemmas
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.HeapLang.Sig.Basic
public import NoStepIndex.HeapLang.Sig.Invariants
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Claims
public import NoStepIndex.HeapLang.Sig.Notation
public import NoStepIndex.HeapLang.Sig.Printing
public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Lib.Lock
public import NoStepIndex.HeapLang.Lib.SpinLock
public import NoStepIndex.HeapLang.Lib.LandinsKnot
public import NoStepIndex.HeapLang.Lib.TicketLock
public import NoStepIndex.HeapLang.Lib.Counter
public import NoStepIndex.HeapLang.Lib.Spawn
public import NoStepIndex.HeapLang.Lib.Par
public import NoStepIndex.HeapLang.Lib.Assert
public import NoStepIndex.HeapLang.Lib.Unwrap
public import NoStepIndex.HeapLang.Lib.Diverge
public import NoStepIndex.HeapLang.Lib.NondetBool
public import NoStepIndex.HeapLang.Lib.Arith
public import NoStepIndex.HeapLang.Lib.Quicksort
public import NoStepIndex.HeapLang.Lib.Array
public import NoStepIndex.HeapLang.Lib.TaskQueue
public import NoStepIndex.HeapLang.Lib.LockedQueue
public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.HeapLang.Lib.RwLock
public import NoStepIndex.HeapLang.Lib.RwSpinLock

/-! # The core

Every module but the case studies, the tests and the limits, grouped in the order of
`docs/two-foundations.md`: the base, which uses neither foundation; stratification (§2);
consistent knowledge (§3); their combination (§4); the formula layer and the calls (§5); the
libraries on the theory; and HeapLang. A group of modules of `Model/` uses its foundation, so a
directory may be split between groups; a module of the program logic is in the group whose section
presents it. -/

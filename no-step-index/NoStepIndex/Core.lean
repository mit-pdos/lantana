module

-- The base, which uses neither foundation: the additions to Iris-Lean, fixed points and
-- coinduction up to a closure, the logic of predicates on a resource algebra and the predicates
-- of a knowledge that move along a polarity
public import NoStepIndex.Prelude.Iris
public import NoStepIndex.Model.Order.Lattice
public import NoStepIndex.Model.Order.GPaco
public import NoStepIndex.Model.Logic.Pred
public import NoStepIndex.Model.Logic.BI
public import NoStepIndex.Model.Logic.Own
public import NoStepIndex.Model.Knowledge.Polarity
-- Stratification: the tower of worlds, fitting, rank inference, the floor; ghost state, labels
-- and saved propositions; invariants, and the ordinals as ranks with rank inference at their
-- numerals; the propositions of the program logic, at the ordinals, and the weakest precondition
-- in the tower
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
public import NoStepIndex.Model.Inv.Bound
public import NoStepIndex.Model.Inv.Namespaces
public import NoStepIndex.Model.Inv.Cells
public import NoStepIndex.Model.Inv.WSat
public import NoStepIndex.Model.Inv.FUpd
public import NoStepIndex.Model.Inv.Fits
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.FUpdLe
public import NoStepIndex.Model.Inv.Soundness
public import NoStepIndex.Model.Inv.Limits
public import NoStepIndex.Model.Inv.Ordinals
public import NoStepIndex.Model.Inv.ProofMode
public import NoStepIndex.IProp
public import NoStepIndex.ProgramLogic.WeakestPre.Core
public import NoStepIndex.ProgramLogic.WeakestPre.CallSpec
public import NoStepIndex.ProgramLogic.WeakestPre.Step
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
public import NoStepIndex.ProgramLogic.WeakestPre.Cofix
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation
public import NoStepIndex.ProgramLogic.WeakestPre.Call
public import NoStepIndex.ProgramLogic.WeakestPre.Link
public import NoStepIndex.ProgramLogic.WeakestPre.Adequacy
public import NoStepIndex.ProgramLogic.WeakestPre.TotalAdequacy
public import NoStepIndex.ProgramLogic.WeakestPre.Fits
-- Consistent knowledge: what is known, at a cut, its characterization, in the logic, the
-- monotone case and a measure
public import NoStepIndex.Model.Knowledge.Knowledge
public import NoStepIndex.Model.Knowledge.Robust
public import NoStepIndex.Model.Knowledge.Strata
public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.Model.Knowledge.Monotone
public import NoStepIndex.Model.Knowledge.Measure
-- The combination: what is known is stored at the rank it speaks of; claims about programs under
-- a bound and their closing, total correctness, their positions, replacement at a family of
-- claims, and what is known under a rank, which fits there
public import NoStepIndex.Model.Combined.KnownFits
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.ProgramLogic.Knowledge.TotalClaims
public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.ProgramLogic.Knowledge.Replacement
public import NoStepIndex.ProgramLogic.Knowledge.AtRank
-- The formula layer, with no language: fragments, formulas and their reading at a level,
-- validities, theories and the one knowledge of a theory, one fragment alone, sums of
-- signatures, codes, the connectives, type codes, invariants and the fragment of their handles,
-- propositions as codes and the reading of a code, replacement at the claims of one fragment, the
-- level above, the stored masked updates
public import NoStepIndex.Model.Formula.Syntax
public import NoStepIndex.Model.Formula.Theory
public import NoStepIndex.Model.Formula.Single
public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.Model.Formula.Connectives
public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Meaning
public import NoStepIndex.Model.Formula.Notation
public import NoStepIndex.Model.Formula.ProofMode
public import NoStepIndex.Model.Formula.Replacement
public import NoStepIndex.Model.Formula.Above
public import NoStepIndex.Model.Formula.Updates
-- The weakest preconditions of a level at a knowledge, and the family of claims read there; the
-- calls, the library of the claims about programs: its validity and rules, the calls alone as a
-- family of claims, replacement at the calls, the import of the call claims of a lower level;
-- the total calls, the library of the claims of total correctness about programs
public import NoStepIndex.ProgramLogic.Formula.WeakestPre
public import NoStepIndex.ProgramLogic.Formula.Calls
public import NoStepIndex.ProgramLogic.Formula.TotalCalls
public import NoStepIndex.ProgramLogic.Formula.CallsAlone
public import NoStepIndex.ProgramLogic.Formula.Replacement
public import NoStepIndex.ProgramLogic.Formula.Import
-- The libraries on the theory, which no theorem of the model or of the program logic rests on:
-- the heap, its algebra, its interface, its model by ownership of the algebra and its model in
-- the tower; Iris's ghost state in the base: tokens, ghost variables, ghost maps, monotone natural
-- numbers
public import NoStepIndex.Lib.Heap.Heap
public import NoStepIndex.Lib.Token
public import NoStepIndex.Lib.GhostVar
public import NoStepIndex.Lib.GhostMap
public import NoStepIndex.Lib.MonoNat
-- The instance: HeapLang, its arrays, its laws, contexts, tactics and adequacy; the signature of a
-- user, its words, its invariants and saved propositions, the standard signatures, adequacy at a
-- signature, its known claims, its notation (Iris-Lean's, read at the signature) and printing, its
-- triples;
-- the verified libraries: the interface of a lock, the spin lock, Landin's knot, the ticket lock,
-- the counters, spawn and par, the assertion, unwrapping an option, a program that runs forever,
-- a boolean chosen by a race, the minimum and the maximum, quicksort, arrays, the interface of a
-- task queue, the queue on a lock, the mailbox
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

The modules of `Prelude/`, `Model/`, `ProgramLogic/`, `Lib/` and `HeapLang/`, in the order of
`docs/two-foundations.md`: the base, which uses neither foundation; stratification (§2);
consistent knowledge (§3); their combination (§4); above it (§5), the formula layer and the
calls; the libraries on the theory, the stored updates, the heap and Iris's ghost state in the
base; and the instance, HeapLang, with its verified libraries (`HeapLang/Lib/`). The modules of
`Model/` in a group use its foundation, which
`scripts/check-layers.py` checks (rule R6): the base neither, the next two one each, the others
both, so a directory may be split between groups. The modules of the program logic are in the
group whose section presents them: the weakest preconditions, which are under a bound, with
stratification, and the claims about programs with the combination.
`lake build NoStepIndex.Core` builds the core without the examples.
-/

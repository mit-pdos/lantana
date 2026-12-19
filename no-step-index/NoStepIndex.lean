module

public import NoStepIndex.Core
-- The tests of the model
-- Invariants: opening, using and closing, one and two nested, under a bound; a stored update;
-- invariants allocated and opened in namespaces
public import NoStepIndex.Tests.Model.Inv.Tower
public import NoStepIndex.Tests.Model.Inv.Namespaces
-- Foundations: storage by rank alone; two claims by knowledge alone; what is known, stored at the
-- rank it speaks of
public import NoStepIndex.Tests.Model.Foundations.Storage
public import NoStepIndex.Tests.Model.Foundations.TwoClaims
public import NoStepIndex.Tests.Model.Foundations.StoredUpdate
-- Knowledge: two strata along a well-founded order
public import NoStepIndex.Tests.Model.Knowledge.Strata
-- Ghost state: worlds as products of components found by instance search, named base state,
-- saved propositions, a one-shot cell, the libraries of first-order ghost state
public import NoStepIndex.Tests.Model.Ghost.Worlds
public import NoStepIndex.Tests.Model.Ghost.BaseNames
public import NoStepIndex.Tests.Model.Ghost.Saved
public import NoStepIndex.Tests.Model.Ghost.OneShot
public import NoStepIndex.Tests.Model.Ghost.Libraries
-- Ranks: the naturals as ranks, rank inference
public import NoStepIndex.Tests.Model.Ranks.Naturals
public import NoStepIndex.Tests.Model.Ranks.Omega
public import NoStepIndex.Tests.Model.Ranks.RankInference
-- Formula: the formula layer at small worlds with no program: two toy validities, the stored
-- updates alone, a third party's library of claims beside them
public import NoStepIndex.Tests.Model.Formula.Sums
public import NoStepIndex.Tests.Model.Formula.TruthLibrary
public import NoStepIndex.Tests.Model.Formula.SmallWorlds
public import NoStepIndex.Tests.Model.Formula.UpdateWorld
public import NoStepIndex.Tests.Model.Formula.ThirdParty

-- The limits of the model: no proposition is equivalent to its own refutation; an update of mixed
-- variance; the diagonal that no decoder reads; the floor of a handle at the rank of its label;
-- the stored updates eliminated at what is known only; no rewriting under a handle
public import NoStepIndex.Limits.Model.NegativeFixpoint
public import NoStepIndex.Limits.Model.WorldUpdate
public import NoStepIndex.Limits.Model.Diagonal
public import NoStepIndex.Limits.Model.FloorHandle
public import NoStepIndex.Limits.Model.UpdateLimit
public import NoStepIndex.Limits.Model.NoRewriteUnderHandle

-- The tests of the program logic
-- The weakest precondition: a tour of HeapLang, a weakest precondition inside an invariant, a
-- limit rank, a back edge right after a return, a client linked with a library it does not see
public import NoStepIndex.Tests.ProgramLogic.WeakestPre.HeapLangBasic
public import NoStepIndex.Tests.ProgramLogic.WeakestPre.Nested
public import NoStepIndex.Tests.ProgramLogic.WeakestPre.OrdinalHeap
public import NoStepIndex.Tests.ProgramLogic.WeakestPre.BackEdge
public import NoStepIndex.Tests.ProgramLogic.WeakestPre.HiddenLibrary
-- Knowledge: claims stored in invariants of their own rank, claims with a result, total claims,
-- a callback that stores itself and a decoder with a floor that knows the same tasks,
-- replacement at one claim, claims against an ambient call specification and its closing, a lower
-- library that runs the programs of the library above it, parts that call each other, a lower
-- library whose callback re-enters it
public import NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask
public import NoStepIndex.Tests.ProgramLogic.Knowledge.KnotFactorial
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Callback
public import NoStepIndex.Tests.ProgramLogic.Knowledge.CallbackDecoder
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Replacement
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Ambient
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Linking
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Mutual
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Reentrant
-- Formula, the calls: the world of the calls, its formulas as labels and the readings of native
-- leaves, a client at abstract signatures and its link at a second world, positions and
-- replacement of codes, a library with a private invariant imported by the level above, a stored
-- program that calls an ambient operation at a level and above it
public import NoStepIndex.Tests.ProgramLogic.Formula.World
public import NoStepIndex.Tests.ProgramLogic.Formula.NativeLeaves
public import NoStepIndex.Tests.ProgramLogic.Formula.Client
public import NoStepIndex.Tests.ProgramLogic.Formula.Link
public import NoStepIndex.Tests.ProgramLogic.Formula.Positions
public import NoStepIndex.Tests.ProgramLogic.Formula.Decorator
public import NoStepIndex.Tests.ProgramLogic.Formula.CellList
public import NoStepIndex.Tests.ProgramLogic.Formula.PrivateReader
public import NoStepIndex.Tests.ProgramLogic.Formula.ImportReader
public import NoStepIndex.Tests.ProgramLogic.Formula.Ambient
-- Formula, two libraries of claims: the world of the calls and the stored updates, claims of the
-- two that mention each other, and the callback at the world of one library and at that of two
public import NoStepIndex.Tests.ProgramLogic.Formula.MixedWorld
public import NoStepIndex.Tests.ProgramLogic.Formula.Integration
public import NoStepIndex.Tests.ProgramLogic.Formula.MixedLink
-- Modules: the contracts of a queue over an abstract weakest precondition, the registration rule,
-- and a backend whose tasks are a closed grammar of jobs, at a family of labels of its own
public import NoStepIndex.Tests.ProgramLogic.Modules.Contracts
public import NoStepIndex.Tests.ProgramLogic.Modules.Registration
public import NoStepIndex.Tests.ProgramLogic.Modules.Mailbox

-- The limits of the program logic: the import without the guard; a closed licence that the runs
-- of what is known at the top knowledge do not include; the plain weakest precondition at what is
-- known is not a known claim, of a load and of a task; no import within one rank; the mailbox
-- admits no registration
public import NoStepIndex.Limits.ProgramLogic.UnguardedImport
public import NoStepIndex.Limits.ProgramLogic.LinkingLimit
public import NoStepIndex.Limits.ProgramLogic.PlainNotKnown
public import NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask
public import NoStepIndex.Limits.ProgramLogic.NoSameRankImport
public import NoStepIndex.Limits.ProgramLogic.MailboxLimit

-- The tests of the tactics of HeapLang, and of their refusals
public import NoStepIndex.Tests.HeapLang.ProofMode
public import NoStepIndex.Tests.HeapLang.ProofModeErrors

-- The tests of the interface
public import NoStepIndex.Tests.Interface.Par
public import NoStepIndex.Tests.Interface.Lock
public import NoStepIndex.Tests.Interface.Var
public import NoStepIndex.Tests.Interface.Extended
public import NoStepIndex.Tests.Interface.Total
public import NoStepIndex.Tests.Interface.Saved
public import NoStepIndex.Tests.Interface.Callback
public import NoStepIndex.Tests.Interface.StoredCaller
public import NoStepIndex.Tests.Interface.Counter
public import NoStepIndex.Tests.Interface.Linking
public import NoStepIndex.Tests.Interface.Iterate
public import NoStepIndex.Tests.Interface.Adequacy
public import NoStepIndex.Tests.Interface.Printing
public import NoStepIndex.Tests.Interface.Codes
public import NoStepIndex.Tests.Interface.ClaimFamily

-- The case studies
public import NoStepIndex.Examples.LockClient
public import NoStepIndex.Examples.LandinsKnot
public import NoStepIndex.Examples.TwoLocks
public import NoStepIndex.Examples.CounterClient
public import NoStepIndex.Examples.ParClient
public import NoStepIndex.Examples.RwLockClient
public import NoStepIndex.Examples.TaskQueue.Clients
public import NoStepIndex.Examples.TaskQueue.Closed
public import NoStepIndex.Examples.Twice
public import NoStepIndex.Examples.EvenOdd
public import NoStepIndex.Examples.Reentrant
public import NoStepIndex.Examples.StoredCallback
public import NoStepIndex.Examples.StoredTask
public import NoStepIndex.Examples.RecursiveMailbox

/-! # NoStepIndex

The core (`Core.lean`), the case studies (`Examples/`), the tests of the rules of the core
(`Tests/`), and a witness for each of its stated limits (`Limits/`). The package's `README.md`
says what the package is and where to read.
-/

module

public import NoStepIndex.Core
-- The examples of the model
-- Limits: no proposition is equivalent to its own refutation; an update of mixed variance;
-- what a decoder fixed in advance reads on the flat world; the floor of a handle at the rank of
-- its label
public import NoStepIndex.Examples.Model.Limits.NegativeFixpoint
public import NoStepIndex.Examples.Model.Limits.WorldUpdate
public import NoStepIndex.Examples.Model.Limits.FlatDecoder
public import NoStepIndex.Examples.Model.Limits.FloorHandle
-- Invariants: opening, using and closing, one and two nested, over any registry; the registry on
-- a flat world
public import NoStepIndex.Examples.Model.Inv.Opening
public import NoStepIndex.Examples.Model.Inv.Tower
public import NoStepIndex.Examples.Model.Inv.Flat
-- Foundations: storage by rank alone; two claims by knowledge alone; what is known, stored at the
-- rank it speaks of
public import NoStepIndex.Examples.Model.Foundations.Storage
public import NoStepIndex.Examples.Model.Foundations.TwoClaims
public import NoStepIndex.Examples.Model.Foundations.StoredUpdate
-- Knowledge: two strata along a well-founded order
public import NoStepIndex.Examples.Model.Knowledge.Strata
-- Ghost state: worlds as products of components found by instance search, named base state,
-- saved propositions, a one-shot cell
public import NoStepIndex.Examples.Model.Ghost.Worlds
public import NoStepIndex.Examples.Model.Ghost.BaseNames
public import NoStepIndex.Examples.Model.Ghost.Saved
public import NoStepIndex.Examples.Model.Ghost.OneShot
-- Ranks: the naturals as ranks, rank inference
public import NoStepIndex.Examples.Model.Ranks.Naturals
public import NoStepIndex.Examples.Model.Ranks.Omega
public import NoStepIndex.Examples.Model.Ranks.RankInference
-- Formula: the formula layer at small worlds with no program: two toy validities, the stored
-- updates alone and their limit, a third party's library of claims beside them, and no rewriting
-- under a handle
public import NoStepIndex.Examples.Model.Formula.TruthLibrary
public import NoStepIndex.Examples.Model.Formula.SmallWorlds
public import NoStepIndex.Examples.Model.Formula.UpdateWorld
public import NoStepIndex.Examples.Model.Formula.UpdateLimit
public import NoStepIndex.Examples.Model.Formula.ThirdParty
public import NoStepIndex.Examples.Model.Formula.NoRewriteUnderHandle

-- The examples of the program logic
-- Basics: a tour of HeapLang, nested invariants, a limit rank, a back edge right after a return,
-- a call specification of a higher-order operation, and a client linked with a library it does
-- not see
public import NoStepIndex.Examples.ProgramLogic.Basics.HeapLangBasic
public import NoStepIndex.Examples.ProgramLogic.Basics.Nested
public import NoStepIndex.Examples.ProgramLogic.Basics.OrdinalHeap
public import NoStepIndex.Examples.ProgramLogic.Basics.BackEdge
public import NoStepIndex.Examples.ProgramLogic.Basics.HigherOrder
public import NoStepIndex.Examples.ProgramLogic.Basics.HiddenLibrary
-- Foundations: a callback that stores itself, proved once and realized by knowledge alone, on a
-- flat world, in the tower, and with a decoder that has a floor
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackFlat
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackDecoder
-- Knowledge: claims stored in invariants of their own rank, claims with a result, total claims,
-- replacement at one claim, claims against an ambient call specification and its closing, a lower
-- library that runs the programs of the library above it, parts that call each other, a lower
-- library whose callback re-enters it, the import without the guard, and a closed licence that
-- the runs of what is known at the top knowledge do not include
public import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask
public import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Replacement
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Linking
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Mutual
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Reentrant
public import NoStepIndex.Examples.ProgramLogic.Knowledge.UnguardedImport
public import NoStepIndex.Examples.ProgramLogic.Knowledge.LinkingLimit
-- Formula, the calls: the world of the calls, its formulas as labels and the readings of native
-- leaves, a client at abstract signatures and its link at a second world, the factorial,
-- positions and replacement of codes, a library with a private invariant imported by the level
-- above, the masks above, a stored program that calls an ambient operation at a level and above
-- it, and the limits
public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Examples.ProgramLogic.Formula.NativeLeaves
public import NoStepIndex.Examples.ProgramLogic.Formula.Client
public import NoStepIndex.Examples.ProgramLogic.Formula.Link
public import NoStepIndex.Examples.ProgramLogic.Formula.Factorial
public import NoStepIndex.Examples.ProgramLogic.Formula.Positions
public import NoStepIndex.Examples.ProgramLogic.Formula.Decorator
public import NoStepIndex.Examples.ProgramLogic.Formula.CellList
public import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
public import NoStepIndex.Examples.ProgramLogic.Formula.ImportReader
public import NoStepIndex.Examples.ProgramLogic.Formula.ExactMasks
public import NoStepIndex.Examples.ProgramLogic.Formula.Ambient
public import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown
public import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnownTask
public import NoStepIndex.Examples.ProgramLogic.Formula.NoSameRankImport
-- Formula, two libraries of claims: the world of the calls and the stored updates, claims of the
-- two that mention each other, and the callback at the world of one library and at that of two
public import NoStepIndex.Examples.ProgramLogic.Formula.MixedWorld
public import NoStepIndex.Examples.ProgramLogic.Formula.Integration
public import NoStepIndex.Examples.ProgramLogic.Formula.MixedLink
-- The library under the queue: its programs, a spin lock, the queue on the lock, the task queue
public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.Programs
public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.Lock
public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.LockedQueue
public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.TaskQueue
-- Modules: libraries verified apart (contracts, a client, providers, two backends, links), and
-- two callbacks registered together
public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
public import NoStepIndex.Examples.ProgramLogic.Modules.Registration
public import NoStepIndex.Examples.ProgramLogic.Modules.Facade
public import NoStepIndex.Examples.ProgramLogic.Modules.Application
public import NoStepIndex.Examples.ProgramLogic.Modules.Providers
public import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox
public import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun
public import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLink
public import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLimit
public import NoStepIndex.Examples.ProgramLogic.Modules.Queue
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLink
public import NoStepIndex.Examples.ProgramLogic.Modules.RegistrationPair

/-! # NoStepIndex

The core (`Core.lean`) and the examples (`Examples/`): tests of the main statements of the
core, and a witness for each of its stated limits. The package's `README.md` says what the
package is and where to read.
-/

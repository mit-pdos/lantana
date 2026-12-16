module

public import NoStepIndex.Theory
-- The examples of the model
-- Limits: no proposition is equivalent to its own refutation; an update of mixed variance;
-- what a decoder fixed in advance reads on the flat world
public import NoStepIndex.Examples.Model.Limits.NegativeFixpoint
public import NoStepIndex.Examples.Model.Limits.WorldUpdate
public import NoStepIndex.Examples.Model.Limits.FlatDecoder
-- Invariants: opening, using and closing, one and two nested, over any registry
public import NoStepIndex.Examples.Model.Inv.Opening
-- Foundations: storage by rank alone; two claims by knowledge alone; what is known, stored at the
-- rank it speaks of
public import NoStepIndex.Examples.Model.Foundations.Storage
public import NoStepIndex.Examples.Model.Foundations.TwoClaims
public import NoStepIndex.Examples.Model.Foundations.StoredUpdate
-- Knowledge: two levels along a well-founded order
public import NoStepIndex.Examples.Model.Knowledge.Strata
-- Ghost state: worlds assembled by instance search, named base state, saved propositions, a
-- one-shot cell
public import NoStepIndex.Examples.Model.Ghost.Worlds
public import NoStepIndex.Examples.Model.Ghost.BaseNames
public import NoStepIndex.Examples.Model.Ghost.Saved
public import NoStepIndex.Examples.Model.Ghost.OneShot
-- Ranks: rank inference
public import NoStepIndex.Examples.Model.Ranks.RankInference

-- The examples of the program logic
-- Basics: a tour of HeapLang, nested invariants, a limit rank, a back edge right after a return
public import NoStepIndex.Examples.ProgramLogic.Basics.HeapLangBasic
public import NoStepIndex.Examples.ProgramLogic.Basics.Nested
public import NoStepIndex.Examples.ProgramLogic.Basics.OrdinalHeap
public import NoStepIndex.Examples.ProgramLogic.Basics.BackEdge
-- Foundations: a callback that stores itself, proved once and realized by knowledge alone, on a
-- flat world, in the tower, and with a decoder that has a floor
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackFlat
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackDecoder
-- Knowledge: claims stored in invariants of their own rank, claims with a result, total claims,
-- replacement at one claim, claims against an ambient call specification and its closing, a lower
-- library that runs the code of the library above it, parts that call each other, a lower library
-- whose callback re-enters it, the import without the guard, a client linked with a library it
-- does not see, a call specification of a higher-order operation, and a licence that is closed
-- and not included above
public import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask
public import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Replacement
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Linking
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Mutual
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Reentrant
public import NoStepIndex.Examples.ProgramLogic.Knowledge.UnguardedImport
public import NoStepIndex.Examples.ProgramLogic.Knowledge.HiddenLibrary
public import NoStepIndex.Examples.ProgramLogic.Knowledge.HigherOrder
public import NoStepIndex.Examples.ProgramLogic.Knowledge.LinkBoundary
-- Formula: the world of the examples, the formulas as labels and the readings of native leaves, a
-- client at an abstract signature and its link at a second assembly, the factorial, positions and
-- replacement of codes, the level above and its masks, stored code that calls an ambient
-- operation at a level and above it, and the limits
public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Examples.ProgramLogic.Formula.NativeLeaves
public import NoStepIndex.Examples.ProgramLogic.Formula.Client
public import NoStepIndex.Examples.ProgramLogic.Formula.Factorial
public import NoStepIndex.Examples.ProgramLogic.Formula.Positions
public import NoStepIndex.Examples.ProgramLogic.Formula.Decorator
public import NoStepIndex.Examples.ProgramLogic.Formula.CellList
public import NoStepIndex.Examples.ProgramLogic.Formula.Link
public import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown
public import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnownTask
public import NoStepIndex.Examples.ProgramLogic.Formula.NoSameRankImport
public import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
public import NoStepIndex.Examples.ProgramLogic.Formula.ImportReader
public import NoStepIndex.Examples.ProgramLogic.Formula.ExactMasks
public import NoStepIndex.Examples.ProgramLogic.Formula.Ambient
public import NoStepIndex.Examples.ProgramLogic.Formula.NoRewriteUnderHandle
-- Modules: libraries verified apart (contracts, a client, providers, two backends, links), the
-- library under the queue, and two callbacks registered together
public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
public import NoStepIndex.Examples.ProgramLogic.Modules.Registration
public import NoStepIndex.Examples.ProgramLogic.Modules.Facade
public import NoStepIndex.Examples.ProgramLogic.Modules.Application
public import NoStepIndex.Examples.ProgramLogic.Modules.Providers
public import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox
public import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun
public import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLink
public import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLimit
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Code
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Lock
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.LockedQueue
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.TaskQueue
public import NoStepIndex.Examples.ProgramLogic.Modules.Queue
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLink
public import NoStepIndex.Examples.ProgramLogic.Modules.RegistrationPair

/-! # NoStepIndex

The theory (`Theory.lean`) and the examples (`Examples/`): tests of the main statements of the
theory, and a witness for each of its stated limits. The package's `README.md` says what the
package is and where to read.
-/


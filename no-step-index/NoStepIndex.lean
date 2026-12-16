import NoStepIndex.Theory
-- The examples of the model
-- Limits: no proposition is equivalent to its own refutation; an update of mixed variance;
-- what a decoder fixed in advance reads on the flat world
import NoStepIndex.Examples.Model.Limits.NegativeFixpoint
import NoStepIndex.Examples.Model.Limits.WorldUpdate
import NoStepIndex.Examples.Model.Limits.FlatDecoder
-- Invariants: opening, using and closing, one and two nested, over any registry
import NoStepIndex.Examples.Model.Inv.Opening
-- Foundations: storage by rank alone; two claims by knowledge alone; what is known, stored at the
-- rank it speaks of
import NoStepIndex.Examples.Model.Foundations.Storage
import NoStepIndex.Examples.Model.Foundations.TwoClaims
import NoStepIndex.Examples.Model.Foundations.StoredUpdate
-- Knowledge: two levels along a well-founded order
import NoStepIndex.Examples.Model.Knowledge.Strata
-- Ghost state: worlds assembled by instance search, named base state, saved propositions, a
-- one-shot cell
import NoStepIndex.Examples.Model.Ghost.Worlds
import NoStepIndex.Examples.Model.Ghost.BaseNames
import NoStepIndex.Examples.Model.Ghost.Saved
import NoStepIndex.Examples.Model.Ghost.OneShot
-- Ranks: rank inference
import NoStepIndex.Examples.Model.Ranks.RankInference
-- Formula: the formula layer at small assemblies with no program: two toy judgments, the stored
-- updates alone and their boundary, a third party's library of claims beside them, and no
-- rewriting under a handle
import NoStepIndex.Examples.Model.Formula.Assembly
import NoStepIndex.Examples.Model.Formula.UpdateAssembly
import NoStepIndex.Examples.Model.Formula.UpdateBoundary
import NoStepIndex.Examples.Model.Formula.ThirdParty
import NoStepIndex.Examples.Model.Formula.NoRewriteUnderHandle

-- The examples of the program logic
-- Basics: a tour of HeapLang, nested invariants, a limit rank, a back edge right after a return
import NoStepIndex.Examples.ProgramLogic.Basics.HeapLangBasic
import NoStepIndex.Examples.ProgramLogic.Basics.Nested
import NoStepIndex.Examples.ProgramLogic.Basics.OrdinalHeap
import NoStepIndex.Examples.ProgramLogic.Basics.BackEdge
-- Foundations: a callback that stores itself, proved once and realized by knowledge alone, on a
-- flat world, in the tower, and with a decoder that has a floor
import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackFlat
import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower
import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackDecoder
-- Knowledge: claims stored in invariants of their own rank, claims with a result, total claims,
-- replacement at one claim, claims against an ambient call specification and its closing, a lower
-- library that runs the code of the library above it, parts that call each other, a lower library
-- whose callback re-enters it, the import without the guard, a client linked with a library it
-- does not see, a call specification of a higher-order operation, and a closed licence that the
-- runs of what is known at the top knowledge do not include
import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask
import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
import NoStepIndex.Examples.ProgramLogic.Knowledge.Replacement
import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient
import NoStepIndex.Examples.ProgramLogic.Knowledge.Linking
import NoStepIndex.Examples.ProgramLogic.Knowledge.Mutual
import NoStepIndex.Examples.ProgramLogic.Knowledge.Reentrant
import NoStepIndex.Examples.ProgramLogic.Knowledge.UnguardedImport
import NoStepIndex.Examples.ProgramLogic.Knowledge.HiddenLibrary
import NoStepIndex.Examples.ProgramLogic.Knowledge.HigherOrder
import NoStepIndex.Examples.ProgramLogic.Knowledge.LinkBoundary
-- Formula, the calls: the world of the calls, its formulas as labels and the readings of native
-- leaves, a client at abstract signatures and its link at a second assembly, the factorial,
-- positions and replacement of codes, a library with a private invariant imported by the level
-- above, the masks above, stored code that calls an ambient operation at a level and above it, and
-- the limits
import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Formula.NativeLeaves
import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Formula.Link
import NoStepIndex.Examples.ProgramLogic.Formula.Factorial
import NoStepIndex.Examples.ProgramLogic.Formula.Positions
import NoStepIndex.Examples.ProgramLogic.Formula.Decorator
import NoStepIndex.Examples.ProgramLogic.Formula.CellList
import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
import NoStepIndex.Examples.ProgramLogic.Formula.ImportReader
import NoStepIndex.Examples.ProgramLogic.Formula.ExactMasks
import NoStepIndex.Examples.ProgramLogic.Formula.Ambient
import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown
import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnownTask
import NoStepIndex.Examples.ProgramLogic.Formula.NoSameRankImport
-- Formula, two libraries of claims: the world of the calls and the stored updates, keys of the two
-- that mention each other, and the callback at the world of one library and at that of two
import NoStepIndex.Examples.ProgramLogic.Formula.MixedWorld
import NoStepIndex.Examples.ProgramLogic.Formula.Integration
import NoStepIndex.Examples.ProgramLogic.Formula.MixedLink
-- Modules: libraries verified apart (contracts, a client, providers, two backends, links), the
-- library under the queue, and two callbacks registered together
import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
import NoStepIndex.Examples.ProgramLogic.Modules.Registration
import NoStepIndex.Examples.ProgramLogic.Modules.Facade
import NoStepIndex.Examples.ProgramLogic.Modules.Application
import NoStepIndex.Examples.ProgramLogic.Modules.Providers
import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLink
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLimit
import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Code
import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Lock
import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.LockedQueue
import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.TaskQueue
import NoStepIndex.Examples.ProgramLogic.Modules.Queue
import NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration
import NoStepIndex.Examples.ProgramLogic.Modules.QueueLink
import NoStepIndex.Examples.ProgramLogic.Modules.RegistrationPair

/-! # NoStepIndex

The theory (`Theory.lean`) and the examples (`Examples/`): tests of the main statements of the
theory, and a witness for each of its stated limits. The package's `README.md` says what the
package is and where to read.
-/

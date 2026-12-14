-- The model, its core
-- Fixed points: lattices, the logic
import NoStepIndex.Model.Order.Lattice
import NoStepIndex.Model.Order.BIFix
-- The logic of upward-closed predicates on a resource algebra
import NoStepIndex.Model.Logic.Pred
import NoStepIndex.Model.Logic.Instance
import NoStepIndex.Model.Logic.Own
-- The stratified model: the tower of worlds
import NoStepIndex.Model.Tower.Rank
import NoStepIndex.Model.Tower.World
import NoStepIndex.Model.Tower.IProp
import NoStepIndex.Model.Tower.Fits
import NoStepIndex.Model.Tower.HasRank
import NoStepIndex.Model.Tower.RankLe
import NoStepIndex.Model.Tower.Floor
import NoStepIndex.Model.Tower.FitsFix
-- Ghost state: ownership, components, names, labels and decoders
import NoStepIndex.Model.Ghost.Own
import NoStepIndex.Model.Ghost.In
import NoStepIndex.Model.Ghost.Names
import NoStepIndex.Model.Ghost.Named
import NoStepIndex.Model.Ghost.Base
import NoStepIndex.Model.Ghost.Labels
-- Knowledge: what is known, robust knowledge, knowledge at a cut, in the logic
import NoStepIndex.Model.Knowledge.Knowledge
import NoStepIndex.Model.Knowledge.Robust
import NoStepIndex.Model.Knowledge.Cut
import NoStepIndex.Model.Knowledge.BIKnowledge

-- The model, its libraries
-- Regimes: knowledge for a monotone, an antitone, a stratified and a measured validity
import NoStepIndex.Model.Regimes.Monotone
import NoStepIndex.Model.Regimes.BIMonotone
import NoStepIndex.Model.Regimes.Antitone
import NoStepIndex.Model.Regimes.Strata
import NoStepIndex.Model.Regimes.Measure
import NoStepIndex.Model.Regimes.BIMeasure
-- Labels: signatures of names, the contract of a recursive block, open blocks
import NoStepIndex.Model.Labels.Signature
import NoStepIndex.Model.Labels.Block
import NoStepIndex.Model.Labels.OpenBlock
-- Saved propositions and predicates: ghost state of their own
import NoStepIndex.Model.Saved.Saved
-- World satisfaction, the masked update and invariants over an abstract registry; the cell of a
-- name, and the registry on a flat world
import NoStepIndex.Model.Inv.Registry
import NoStepIndex.Model.Inv.NSet
import NoStepIndex.Model.Inv.WSat
import NoStepIndex.Model.Inv.FUpd
import NoStepIndex.Model.Inv.Invariants
import NoStepIndex.Model.Inv.Plain
import NoStepIndex.Model.Inv.WorldOrder
import NoStepIndex.Model.Inv.Cell
import NoStepIndex.Model.Inv.Flat
-- Invariants in the tower: the registry as ghost state, the cut, invariants, the order of worlds
import NoStepIndex.Model.InvTower.Registry
import NoStepIndex.Model.InvTower.Cut
import NoStepIndex.Model.InvTower.Invariants
import NoStepIndex.Model.InvTower.WorldOrder
-- Contracts: anchored fixed points of relational tests, descent
import NoStepIndex.Model.Contracts.Antitone
import NoStepIndex.Model.Contracts.Reflection
import NoStepIndex.Model.Contracts.Descent
-- Heap: the heap, its resource algebra, the heap in the tower
import NoStepIndex.Model.Heap.HeapCam
import NoStepIndex.Model.Heap.Heap
import NoStepIndex.Model.Heap.HeapTower
-- Tokens: ghost names for the instances of a knowledge that grows at run time
import NoStepIndex.Model.Tokens.RegCam
import NoStepIndex.Model.Tokens.Tokens
import NoStepIndex.Model.Tokens.TokensTower
import NoStepIndex.Model.Tokens.InvFam
-- Scopes: the ghost state over monotone predicates
import NoStepIndex.Model.Scoped.Instance

-- The model, where stratification meets consistent knowledge: what is known is stored in the
-- tower, the solutions of a recursive block, descent in the tower
import NoStepIndex.Model.Combined.Support
import NoStepIndex.Model.Combined.Block
import NoStepIndex.Model.Combined.Descent

-- The program logic, its core
-- Coinduction up to a closure, the closing theorem
import NoStepIndex.ProgramLogic.Coinduction.GPaco
import NoStepIndex.ProgramLogic.Coinduction.Simulation
import NoStepIndex.ProgramLogic.Coinduction.Closing
-- The judgment relative to hypotheses and an interface, over an abstract registry and any
-- decoder: linking, adequacy, the licence of a knowledge (families over tokens)
import NoStepIndex.ProgramLogic.Judgment.Core
import NoStepIndex.ProgramLogic.Judgment.Iface
import NoStepIndex.ProgramLogic.Judgment.CallSpec
import NoStepIndex.ProgramLogic.Judgment.Closure
import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
import NoStepIndex.ProgramLogic.Judgment.Judgment
import NoStepIndex.ProgramLogic.Judgment.World
import NoStepIndex.ProgramLogic.Judgment.Call
import NoStepIndex.ProgramLogic.Judgment.Link
import NoStepIndex.ProgramLogic.Judgment.WeakestPre
import NoStepIndex.ProgramLogic.Judgment.Adequacy
import NoStepIndex.ProgramLogic.Judgment.Total.Adequacy
import NoStepIndex.ProgramLogic.Judgment.Implements
import NoStepIndex.ProgramLogic.Judgment.Compose
import NoStepIndex.ProgramLogic.Judgment.Licence
-- The judgment in the tower: levels, the licence of a knowledge in the tower
import NoStepIndex.ProgramLogic.Level.WeakestPre
import NoStepIndex.ProgramLogic.Level.Adequacy
import NoStepIndex.ProgramLogic.Level.Compose
import NoStepIndex.ProgramLogic.Level.Level
import NoStepIndex.ProgramLogic.Level.Licence

-- The program logic, its libraries
-- Stored judgments: what is known for the step of the program
import NoStepIndex.ProgramLogic.Stored.Judgment
-- Knowledge, for programs: claims
import NoStepIndex.ProgramLogic.Knowledge.Claims
import NoStepIndex.ProgramLogic.Knowledge.ClaimsTotal
import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.ProgramLogic.Knowledge.Replacement
-- Tokens: a table of tokens is a consistent knowledge
import NoStepIndex.ProgramLogic.Tokens.Table
-- Scopes: the judgment over monotone predicates
import NoStepIndex.ProgramLogic.Scoped.Instance

-- The program logic, where stratification meets consistent knowledge: stored judgments and claims
-- in the tower
import NoStepIndex.ProgramLogic.Combined.Stored
import NoStepIndex.ProgramLogic.Combined.Claims

-- The program logic, above the combination: one open formula language for the contracts of a
-- rank (fragments, formulas and levels, codes, the connectives, binder codes, invariants and the
-- fragment of their handles, the level above, replacement for codes)
import NoStepIndex.ProgramLogic.Formula.Formula
import NoStepIndex.ProgramLogic.Formula.Code
import NoStepIndex.ProgramLogic.Formula.Logic
import NoStepIndex.ProgramLogic.Formula.Binders
import NoStepIndex.ProgramLogic.Formula.Invariants
import NoStepIndex.ProgramLogic.Formula.Import
import NoStepIndex.ProgramLogic.Formula.Replacement

-- The instance: HeapLang, its adequacy, with tokens and over monotone predicates
import NoStepIndex.HeapLang.Basic
import NoStepIndex.HeapLang.Laws
import NoStepIndex.HeapLang.Reshape
import NoStepIndex.HeapLang.Exec
import NoStepIndex.HeapLang.Total
import NoStepIndex.HeapLang.Tactics
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy
import NoStepIndex.HeapLang.TokensAdequacy
import NoStepIndex.HeapLang.Scoped

-- The examples of the model
-- Examples: Basics
import NoStepIndex.Examples.Model.Basics.NegativeFixpoint
import NoStepIndex.Examples.Model.Basics.ProofMode
-- Examples: Foundations (exact storage, by rank alone; two claims, by knowledge alone)
import NoStepIndex.Examples.Model.Foundations.Storage
import NoStepIndex.Examples.Model.Foundations.TwoClaims
-- Examples: Order
import NoStepIndex.Examples.Model.Order.MixedFixpoint
-- Examples: Knowledge (what is known, stored at its own rank, with no program)
import NoStepIndex.Examples.Model.Knowledge.StoredUpdate
import NoStepIndex.Examples.Model.Knowledge.MeasuredUpdate
-- Examples: Ghost
import NoStepIndex.Examples.Model.Ghost.Worlds
import NoStepIndex.Examples.Model.Ghost.BaseNames
import NoStepIndex.Examples.Model.Ghost.Saved
import NoStepIndex.Examples.Model.Ghost.SavedSelf
-- Examples: Labels
import NoStepIndex.Examples.Model.Labels.Calculations
import NoStepIndex.Examples.Model.Labels.Lookup
import NoStepIndex.Examples.Model.Labels.LabelSum
import NoStepIndex.Examples.Model.Labels.WorldUpdate
-- Examples: Contracts
import NoStepIndex.Examples.Model.Contracts.Continuation
import NoStepIndex.Examples.Model.Contracts.PositiveCone
import NoStepIndex.Examples.Model.Contracts.RelationalTests
import NoStepIndex.Examples.Model.Contracts.Switch.Hart
import NoStepIndex.Examples.Model.Contracts.Switch.FixedHandler
import NoStepIndex.Examples.Model.Contracts.Switch.ReflectionRegistry
import NoStepIndex.Examples.Model.Contracts.Switch.Instance
-- Examples: Tokens
import NoStepIndex.Examples.Model.Tokens.NoUniversalTable

-- The examples of the program logic
-- Examples: Basics
import NoStepIndex.Examples.ProgramLogic.Basics.HeapLangBasic
import NoStepIndex.Examples.ProgramLogic.Basics.InvNotCovariant
import NoStepIndex.Examples.ProgramLogic.Basics.Nested
import NoStepIndex.Examples.ProgramLogic.Basics.OrdinalHeap
-- Examples: Foundations (a callback that stores itself, by knowledge alone; on a flat world; in
-- the tower, where both foundations meet; the decoder with no floor at the first rank)
import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackFlat
import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower
import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackDecoder
-- Examples: Library
import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueCode
import NoStepIndex.Examples.ProgramLogic.Library.Lock
import NoStepIndex.Examples.ProgramLogic.Library.LockedQueue
import NoStepIndex.Examples.ProgramLogic.Library.WithLock
import NoStepIndex.Examples.ProgramLogic.Library.ModifyOnWithLock
import NoStepIndex.Examples.ProgramLogic.Library.TaskQueue
import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueClient
import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueKnown
-- Examples: Compose
import NoStepIndex.Examples.ProgramLogic.Compose.MixedFixpoint
import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueLock
import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueWithLock
import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueWorlds
-- Examples: Knowledge
import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask
import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTaskTotal
import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
import NoStepIndex.Examples.ProgramLogic.Knowledge.TwoLevels
-- Examples: Formula (contracts written as formulas: the world, a client at an abstract
-- signature, cells; a claim in a postcondition, the positions of a claim, a slot, a decorator
-- moved along a polarity, a list of cells; the client linked at a second assembly; the limits of
-- the weakest precondition at what is known, the import of a lower world, no rewriting under a
-- handle)
import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Formula.Cells
import NoStepIndex.Examples.ProgramLogic.Formula.Nested
import NoStepIndex.Examples.ProgramLogic.Formula.Positions
import NoStepIndex.Examples.ProgramLogic.Formula.Slot
import NoStepIndex.Examples.ProgramLogic.Formula.Decorator
import NoStepIndex.Examples.ProgramLogic.Formula.CellList
import NoStepIndex.Examples.ProgramLogic.Formula.Link
import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown
import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnownCall
import NoStepIndex.Examples.ProgramLogic.Formula.NoSameRankImport
import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
import NoStepIndex.Examples.ProgramLogic.Formula.ImportReader
import NoStepIndex.Examples.ProgramLogic.Formula.NoRewriteUnderHandle
-- Examples: Stored
import NoStepIndex.Examples.ProgramLogic.Stored.StoredCodeFloor
import NoStepIndex.Examples.ProgramLogic.Stored.TaskQueueFloor
-- Examples: Labels
import NoStepIndex.Examples.ProgramLogic.Labels.NodeInvariants
import NoStepIndex.Examples.ProgramLogic.Labels.SameInvariantWP
-- Examples: Contracts
import NoStepIndex.Examples.ProgramLogic.Contracts.ContinuationInvariant
import NoStepIndex.Examples.ProgramLogic.Contracts.SlotContract
-- Examples: Static
import NoStepIndex.Examples.ProgramLogic.Static.LockStatic
import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueStatic
import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueLockStatic
import NoStepIndex.Examples.ProgramLogic.Static.LockHandle
import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueCompose
import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueStaticClient
-- Examples: Tokens
import NoStepIndex.Examples.ProgramLogic.Tokens.ClosuresSpec
import NoStepIndex.Examples.ProgramLogic.Tokens.Closures
import NoStepIndex.Examples.ProgramLogic.Tokens.ClosuresClient
import NoStepIndex.Examples.ProgramLogic.Tokens.OneShot
import NoStepIndex.Examples.ProgramLogic.Tokens.SavedFn
import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueue
import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueueClient
import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueueSaved
import NoStepIndex.Examples.ProgramLogic.Tokens.Submit
import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueueTwo
-- Examples: Scoped
import NoStepIndex.Examples.ProgramLogic.Scoped.LockScoped
-- Examples: Kernel
import NoStepIndex.Examples.ProgramLogic.Kernel.Machine
import NoStepIndex.Examples.ProgramLogic.Kernel.Rules
import NoStepIndex.Examples.ProgramLogic.Kernel.Store
import NoStepIndex.Examples.ProgramLogic.Kernel.Sched
import NoStepIndex.Examples.ProgramLogic.Kernel.Boot
import NoStepIndex.Examples.ProgramLogic.Kernel.Coop
import NoStepIndex.Examples.ProgramLogic.Kernel.SwtchRoutine
import NoStepIndex.Examples.ProgramLogic.Kernel.CoopRoutine
import NoStepIndex.Examples.ProgramLogic.Kernel.Fork
import NoStepIndex.Examples.ProgramLogic.Kernel.LockSched
import NoStepIndex.Examples.ProgramLogic.Kernel.LockKernel
import NoStepIndex.Examples.ProgramLogic.Kernel.Preempt
import NoStepIndex.Examples.ProgramLogic.Kernel.Smoke
-- Examples: Modules (libraries verified apart: contracts, clients, providers, backends, links)
import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
import NoStepIndex.Examples.ProgramLogic.Modules.Registration
import NoStepIndex.Examples.ProgramLogic.Modules.Facade
import NoStepIndex.Examples.ProgramLogic.Modules.Application
import NoStepIndex.Examples.ProgramLogic.Modules.PumpBody
import NoStepIndex.Examples.ProgramLogic.Modules.CounterBody
import NoStepIndex.Examples.ProgramLogic.Modules.AdapterBody
import NoStepIndex.Examples.ProgramLogic.Modules.Providers
import NoStepIndex.Examples.ProgramLogic.Modules.BatchBody
import NoStepIndex.Examples.ProgramLogic.Modules.BatchProvider
import NoStepIndex.Examples.ProgramLogic.Modules.Relay
import NoStepIndex.Examples.ProgramLogic.Modules.RelayPair
import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLink
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLimit
import NoStepIndex.Examples.ProgramLogic.Modules.Queue
import NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration
import NoStepIndex.Examples.ProgramLogic.Modules.QueueLink

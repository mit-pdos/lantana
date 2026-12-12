module

-- The model, its core
-- Fixed points: lattices, the logic
public import NoStepIndex.Model.Order.Lattice
public import NoStepIndex.Model.Order.BIFix
-- The logic of upward-closed predicates on a resource algebra
public import NoStepIndex.Model.Logic.Pred
public import NoStepIndex.Model.Logic.Instance
public import NoStepIndex.Model.Logic.Own
-- The stratified model: the tower of worlds
public import NoStepIndex.Model.Tower.Rank
public import NoStepIndex.Model.Tower.World
public import NoStepIndex.Model.Tower.IProp
public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Tower.HasRank
public import NoStepIndex.Model.Tower.RankLe
public import NoStepIndex.Model.Tower.Floor
public import NoStepIndex.Model.Tower.FitsFix
-- Ghost state: ownership, components, names, labels and decoders
public import NoStepIndex.Model.Ghost.Own
public import NoStepIndex.Model.Ghost.In
public import NoStepIndex.Model.Ghost.Names
public import NoStepIndex.Model.Ghost.Named
public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.Ghost.Labels
-- Knowledge: what is known, robust knowledge, knowledge at a cut, in the logic
public import NoStepIndex.Model.Knowledge.Knowledge
public import NoStepIndex.Model.Knowledge.Robust
public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.BIKnowledge

-- The model, its libraries
-- Regimes: knowledge for a monotone, an antitone, a stratified and a measured validity
public import NoStepIndex.Model.Regimes.Monotone
public import NoStepIndex.Model.Regimes.BIMonotone
public import NoStepIndex.Model.Regimes.Antitone
public import NoStepIndex.Model.Regimes.Strata
public import NoStepIndex.Model.Regimes.Measure
public import NoStepIndex.Model.Regimes.BIMeasure
-- Labels: signatures of names, the contract of a recursive block, open blocks
public import NoStepIndex.Model.Labels.Signature
public import NoStepIndex.Model.Labels.Block
public import NoStepIndex.Model.Labels.OpenBlock
-- Saved propositions and predicates: ghost state of their own
public import NoStepIndex.Model.Saved.Saved
-- World satisfaction, the masked update and invariants over an abstract registry; the cell of a
-- name, and the registry on a flat world
public import NoStepIndex.Model.Inv.Registry
public import NoStepIndex.Model.Inv.NSet
public import NoStepIndex.Model.Inv.WSat
public import NoStepIndex.Model.Inv.FUpd
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Plain
public import NoStepIndex.Model.Inv.WorldOrder
public import NoStepIndex.Model.Inv.Cell
public import NoStepIndex.Model.Inv.Flat
-- Invariants in the tower: the registry as ghost state, the cut, invariants, the order of worlds
public import NoStepIndex.Model.InvTower.Registry
public import NoStepIndex.Model.InvTower.Cut
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.InvTower.WorldOrder
-- Contracts: anchored fixed points of relational tests, descent
public import NoStepIndex.Model.Contracts.Antitone
public import NoStepIndex.Model.Contracts.Reflection
public import NoStepIndex.Model.Contracts.Descent
-- Heap: the heap, its resource algebra, the heap in the tower
public import NoStepIndex.Model.Heap.HeapCam
public import NoStepIndex.Model.Heap.Heap
public import NoStepIndex.Model.Heap.HeapTower
-- Tokens: ghost names for the instances of a knowledge that grows at run time
public import NoStepIndex.Model.Tokens.RegCam
public import NoStepIndex.Model.Tokens.Tokens
public import NoStepIndex.Model.Tokens.TokensTower
public import NoStepIndex.Model.Tokens.InvFam
-- Scopes: the ghost state over monotone predicates
public import NoStepIndex.Model.Scoped.Instance

-- The model, where stratification meets consistent knowledge: what is known is stored in the
-- tower, the solutions of a recursive block, descent in the tower
public import NoStepIndex.Model.Combined.Support
public import NoStepIndex.Model.Combined.Block
public import NoStepIndex.Model.Combined.Descent

-- The program logic, its core
-- Coinduction up to a closure, the closing theorem
public import NoStepIndex.ProgramLogic.Coinduction.GPaco
public import NoStepIndex.ProgramLogic.Coinduction.Simulation
public import NoStepIndex.ProgramLogic.Coinduction.Closing
-- The judgment relative to hypotheses and an interface, over an abstract registry and any
-- decoder: linking, adequacy, the licence of a knowledge (families over tokens)
public import NoStepIndex.ProgramLogic.Judgment.Core
public import NoStepIndex.ProgramLogic.Judgment.Iface
public import NoStepIndex.ProgramLogic.Judgment.CallSpec
public import NoStepIndex.ProgramLogic.Judgment.Closure
public import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
public import NoStepIndex.ProgramLogic.Judgment.Judgment
public import NoStepIndex.ProgramLogic.Judgment.World
public import NoStepIndex.ProgramLogic.Judgment.Call
public import NoStepIndex.ProgramLogic.Judgment.Link
public import NoStepIndex.ProgramLogic.Judgment.WeakestPre
public import NoStepIndex.ProgramLogic.Judgment.Adequacy
public import NoStepIndex.ProgramLogic.Judgment.Total.Adequacy
public import NoStepIndex.ProgramLogic.Judgment.Implements
public import NoStepIndex.ProgramLogic.Judgment.Compose
public import NoStepIndex.ProgramLogic.Judgment.Licence
-- The judgment in the tower: levels, the licence of a knowledge in the tower
public import NoStepIndex.ProgramLogic.Level.WeakestPre
public import NoStepIndex.ProgramLogic.Level.Adequacy
public import NoStepIndex.ProgramLogic.Level.Compose
public import NoStepIndex.ProgramLogic.Level.Level
public import NoStepIndex.ProgramLogic.Level.Licence

-- The program logic, its libraries
-- Stored judgments: what is known for the step of the program
public import NoStepIndex.ProgramLogic.Stored.Judgment
-- Knowledge, for programs: claims
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.ProgramLogic.Knowledge.ClaimsTotal
-- Tokens: a table of tokens is a consistent knowledge
public import NoStepIndex.ProgramLogic.Tokens.Table
-- Scopes: the judgment over monotone predicates
public import NoStepIndex.ProgramLogic.Scoped.Instance

-- The program logic, where stratification meets consistent knowledge: stored judgments and claims
-- in the tower
public import NoStepIndex.ProgramLogic.Combined.Stored
public import NoStepIndex.ProgramLogic.Combined.Claims

-- The instance: HeapLang, its adequacy, with tokens and over monotone predicates
public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.HeapLang.Laws
public import NoStepIndex.HeapLang.Reshape
public import NoStepIndex.HeapLang.Exec
public import NoStepIndex.HeapLang.Total
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.HeapLang.TokensAdequacy
public import NoStepIndex.HeapLang.Scoped

-- The examples of the model
-- Examples: Basics
public import NoStepIndex.Examples.Model.Basics.NegativeFixpoint
public import NoStepIndex.Examples.Model.Basics.ProofMode
-- Examples: Foundations (exact storage, by rank alone; two claims, by knowledge alone)
public import NoStepIndex.Examples.Model.Foundations.Storage
public import NoStepIndex.Examples.Model.Foundations.TwoClaims
-- Examples: Order
public import NoStepIndex.Examples.Model.Order.MixedFixpoint
-- Examples: Knowledge (what is known, stored at its own rank, with no program)
public import NoStepIndex.Examples.Model.Knowledge.StoredUpdate
public import NoStepIndex.Examples.Model.Knowledge.MeasuredUpdate
-- Examples: Ghost
public import NoStepIndex.Examples.Model.Ghost.Worlds
public import NoStepIndex.Examples.Model.Ghost.BaseNames
public import NoStepIndex.Examples.Model.Ghost.Saved
public import NoStepIndex.Examples.Model.Ghost.SavedSelf
-- Examples: Labels
public import NoStepIndex.Examples.Model.Labels.Calculations
public import NoStepIndex.Examples.Model.Labels.Lookup
public import NoStepIndex.Examples.Model.Labels.LabelSum
public import NoStepIndex.Examples.Model.Labels.WorldUpdate
-- Examples: Contracts
public import NoStepIndex.Examples.Model.Contracts.Continuation
public import NoStepIndex.Examples.Model.Contracts.PositiveCone
public import NoStepIndex.Examples.Model.Contracts.RelationalTests
public import NoStepIndex.Examples.Model.Contracts.Switch.Hart
public import NoStepIndex.Examples.Model.Contracts.Switch.FixedHandler
public import NoStepIndex.Examples.Model.Contracts.Switch.ReflectionRegistry
public import NoStepIndex.Examples.Model.Contracts.Switch.Instance
-- Examples: Tokens
public import NoStepIndex.Examples.Model.Tokens.NoUniversalTable

-- The examples of the program logic
-- Examples: Basics
public import NoStepIndex.Examples.ProgramLogic.Basics.HeapLangBasic
public import NoStepIndex.Examples.ProgramLogic.Basics.InvNotCovariant
public import NoStepIndex.Examples.ProgramLogic.Basics.Nested
public import NoStepIndex.Examples.ProgramLogic.Basics.OrdinalHeap
-- Examples: Foundations (a callback that stores itself, by knowledge alone; on a flat world; in
-- the tower, where both foundations meet; the decoder with no floor at the first rank)
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackFlat
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower
public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackDecoder
-- Examples: Library
public import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueCode
public import NoStepIndex.Examples.ProgramLogic.Library.Lock
public import NoStepIndex.Examples.ProgramLogic.Library.LockedQueue
public import NoStepIndex.Examples.ProgramLogic.Library.WithLock
public import NoStepIndex.Examples.ProgramLogic.Library.ModifyOnWithLock
public import NoStepIndex.Examples.ProgramLogic.Library.TaskQueue
public import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueClient
-- Examples: Compose
public import NoStepIndex.Examples.ProgramLogic.Compose.MixedFixpoint
public import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueLock
public import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueWithLock
public import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueWorlds
-- Examples: Knowledge
public import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask
public import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTaskTotal
public import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
public import NoStepIndex.Examples.ProgramLogic.Knowledge.TwoLevels
-- Examples: Stored
public import NoStepIndex.Examples.ProgramLogic.Stored.StoredCodeFloor
public import NoStepIndex.Examples.ProgramLogic.Stored.TaskQueueFloor
-- Examples: Labels
public import NoStepIndex.Examples.ProgramLogic.Labels.NodeInvariants
public import NoStepIndex.Examples.ProgramLogic.Labels.SameInvariantWP
-- Examples: Contracts
public import NoStepIndex.Examples.ProgramLogic.Contracts.ContinuationInvariant
public import NoStepIndex.Examples.ProgramLogic.Contracts.SlotContract
-- Examples: Static
public import NoStepIndex.Examples.ProgramLogic.Static.LockStatic
public import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueStatic
public import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueLockStatic
public import NoStepIndex.Examples.ProgramLogic.Static.LockHandle
public import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueCompose
public import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueStaticClient
-- Examples: Tokens
public import NoStepIndex.Examples.ProgramLogic.Tokens.ClosuresSpec
public import NoStepIndex.Examples.ProgramLogic.Tokens.Closures
public import NoStepIndex.Examples.ProgramLogic.Tokens.ClosuresClient
public import NoStepIndex.Examples.ProgramLogic.Tokens.OneShot
public import NoStepIndex.Examples.ProgramLogic.Tokens.SavedFn
public import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueue
public import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueueClient
public import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueueSaved
public import NoStepIndex.Examples.ProgramLogic.Tokens.Submit
public import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueueTwo
-- Examples: Scoped
public import NoStepIndex.Examples.ProgramLogic.Scoped.LockScoped
-- Examples: Kernel
public import NoStepIndex.Examples.ProgramLogic.Kernel.Machine
public import NoStepIndex.Examples.ProgramLogic.Kernel.Rules
public import NoStepIndex.Examples.ProgramLogic.Kernel.Store
public import NoStepIndex.Examples.ProgramLogic.Kernel.Sched
public import NoStepIndex.Examples.ProgramLogic.Kernel.Boot
public import NoStepIndex.Examples.ProgramLogic.Kernel.Coop
public import NoStepIndex.Examples.ProgramLogic.Kernel.SwtchRoutine
public import NoStepIndex.Examples.ProgramLogic.Kernel.CoopRoutine
public import NoStepIndex.Examples.ProgramLogic.Kernel.Fork
public import NoStepIndex.Examples.ProgramLogic.Kernel.LockSched
public import NoStepIndex.Examples.ProgramLogic.Kernel.LockKernel
public import NoStepIndex.Examples.ProgramLogic.Kernel.Preempt
public import NoStepIndex.Examples.ProgramLogic.Kernel.Smoke


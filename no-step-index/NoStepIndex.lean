-- The core theory
-- The logic of upward-closed predicates on a resource algebra
import NoStepIndex.Core.Logic.Pred
import NoStepIndex.Core.Logic.Instance
import NoStepIndex.Core.Logic.Own
-- The resource algebra of the registries
import NoStepIndex.Core.Algebra.Cell
-- Fixed points: lattices, the logic, coinduction up to a closure, the closing theorem
import NoStepIndex.Core.Fixpoint.Lattice
import NoStepIndex.Core.Fixpoint.BIFix
import NoStepIndex.Core.Fixpoint.GPaco
import NoStepIndex.Core.Fixpoint.Simulation
-- World satisfaction, the masked update and invariants over an abstract registry
import NoStepIndex.Core.Inv.Registry
import NoStepIndex.Core.Inv.NSet
import NoStepIndex.Core.Inv.WSat
import NoStepIndex.Core.Inv.FUpd
import NoStepIndex.Core.Inv.Invariants
import NoStepIndex.Core.Inv.Plain
import NoStepIndex.Core.Inv.WorldOrder
-- The judgment relative to hypotheses and an interface, over an abstract registry and any
-- decoder: linking, adequacy
import NoStepIndex.Core.Program.Core
import NoStepIndex.Core.Program.Iface
import NoStepIndex.Core.Program.CallSpec
import NoStepIndex.Core.Program.Closure
import NoStepIndex.Core.Program.Total.Judgment
import NoStepIndex.Core.Program.Judgment
import NoStepIndex.Core.Program.World
import NoStepIndex.Core.Program.Call
import NoStepIndex.Core.Program.Link
import NoStepIndex.Core.Program.WeakestPre
import NoStepIndex.Core.Program.Adequacy
import NoStepIndex.Core.Program.Total.Adequacy
import NoStepIndex.Core.Program.Implements
import NoStepIndex.Core.Program.Compose
-- The stratified model: the tower of worlds
import NoStepIndex.Core.Tower.Rank
import NoStepIndex.Core.Tower.World
import NoStepIndex.Core.Tower.IProp
import NoStepIndex.Core.Tower.Fits
import NoStepIndex.Core.Tower.HasRank
import NoStepIndex.Core.Tower.RankLe
import NoStepIndex.Core.Tower.Floor
import NoStepIndex.Core.Tower.FitsFix
import NoStepIndex.Core.Tower.Registry
import NoStepIndex.Core.Tower.Decoder
import NoStepIndex.Core.Tower.Cut
import NoStepIndex.Core.Tower.Invariants
import NoStepIndex.Core.Tower.WorldOrder
-- The judgment in the tower: levels
import NoStepIndex.Core.Level.WeakestPre
import NoStepIndex.Core.Level.Adequacy
import NoStepIndex.Core.Level.Compose
import NoStepIndex.Core.Level.Level

-- The object language: the heap and HeapLang
import NoStepIndex.Lang.HeapCam
import NoStepIndex.Lang.Heap
import NoStepIndex.Lang.HeapTower
import NoStepIndex.Lang.HeapLang.Basic
import NoStepIndex.Lang.HeapLang.Laws
import NoStepIndex.Lang.HeapLang.Reshape
import NoStepIndex.Lang.HeapLang.Exec
import NoStepIndex.Lang.HeapLang.Total
import NoStepIndex.Lang.HeapLang.Tactics
import NoStepIndex.Lang.HeapLang
import NoStepIndex.Lang.HeapAdequacy

-- The libraries: techniques derived from the core
-- Knowledge: consistent knowledge, knowledge at a cut, in the logic and stored in the tower
import NoStepIndex.Lib.Knowledge.Knowledge
import NoStepIndex.Lib.Knowledge.Cut
import NoStepIndex.Lib.Knowledge.BIKnowledge
import NoStepIndex.Lib.Knowledge.Tower
-- Regimes: knowledge for a monotone, an antitone, a stratified and a measured validity
import NoStepIndex.Lib.Regimes.Monotone
import NoStepIndex.Lib.Regimes.BIMonotone
import NoStepIndex.Lib.Regimes.Antitone
import NoStepIndex.Lib.Regimes.Strata
import NoStepIndex.Lib.Regimes.Measure
-- Knowledge, for programs: the closing theorem, the licence of a knowledge, claims
import NoStepIndex.Lib.Knowledge.Closing
import NoStepIndex.Lib.Knowledge.Licence
import NoStepIndex.Lib.Knowledge.LicenceTower
import NoStepIndex.Lib.Knowledge.Claims
import NoStepIndex.Lib.Knowledge.ClaimsTotal
import NoStepIndex.Lib.Knowledge.ClaimsTower
-- Stored judgments: what is known for the step of the program
import NoStepIndex.Lib.Stored.Judgment
-- Labels: recursive blocks, label signatures, saved propositions
import NoStepIndex.Lib.Labels.Block
import NoStepIndex.Lib.Labels.Signature
import NoStepIndex.Lib.Labels.Saved
-- Contracts: anchored fixed points of relational tests, descent
import NoStepIndex.Lib.Contracts.Antitone
import NoStepIndex.Lib.Contracts.Reflection
import NoStepIndex.Lib.Contracts.Descent
import NoStepIndex.Lib.Contracts.DescentTower
-- Tokens: ghost names for the instances of a knowledge that grows at run time
import NoStepIndex.Lib.Tokens.RegCam
import NoStepIndex.Lib.Tokens.Tokens
import NoStepIndex.Lib.Tokens.TokensTower
import NoStepIndex.Lib.Tokens.InvFam
import NoStepIndex.Lib.Tokens.Adequacy
import NoStepIndex.Lib.Tokens.Table
-- Scopes: the ghost state over monotone predicates, the judgment over them, its HeapLang instance
import NoStepIndex.Lib.Scoped.Lift
import NoStepIndex.Lib.Scoped.Instance
import NoStepIndex.Lib.Scoped.HeapLang

-- The examples
-- Examples: Basics
import NoStepIndex.Examples.Basics.HeapLangBasic
import NoStepIndex.Examples.Basics.InvNotCovariant
import NoStepIndex.Examples.Basics.NegativeFixpoint
import NoStepIndex.Examples.Basics.Nested
import NoStepIndex.Examples.Basics.OrdinalHeap
import NoStepIndex.Examples.Basics.ProofMode
-- Examples: Library
import NoStepIndex.Examples.Library.TaskQueueCode
import NoStepIndex.Examples.Library.Lock
import NoStepIndex.Examples.Library.LockedQueue
import NoStepIndex.Examples.Library.WithLock
import NoStepIndex.Examples.Library.ModifyOnWithLock
import NoStepIndex.Examples.Library.TaskQueue
import NoStepIndex.Examples.Library.TaskQueueClient
-- Examples: Compose
import NoStepIndex.Examples.Compose.MixedFixpointOrder
import NoStepIndex.Examples.Compose.MixedFixpoint
import NoStepIndex.Examples.Compose.TaskQueueLock
import NoStepIndex.Examples.Compose.TaskQueueWithLock
import NoStepIndex.Examples.Compose.TaskQueueWorlds
-- Examples: Knowledge
import NoStepIndex.Examples.Knowledge.StoredTask
import NoStepIndex.Examples.Knowledge.StoredTaskFlat
import NoStepIndex.Examples.Knowledge.StoredTaskTotal
import NoStepIndex.Examples.Knowledge.KnotFactorial
import NoStepIndex.Examples.Knowledge.TwoLevels
-- Examples: Stored
import NoStepIndex.Examples.Stored.StoredCodeFloor
import NoStepIndex.Examples.Stored.TaskQueueFloor
-- Examples: Labels
import NoStepIndex.Examples.Labels.Saved
import NoStepIndex.Examples.Labels.Calculations
import NoStepIndex.Examples.Labels.Lookup
import NoStepIndex.Examples.Labels.LabelSum
import NoStepIndex.Examples.Labels.NodeInvariants
import NoStepIndex.Examples.Labels.SameInvariantWP
import NoStepIndex.Examples.Labels.WorldUpdate
-- Examples: Contracts
import NoStepIndex.Examples.Contracts.Continuation
import NoStepIndex.Examples.Contracts.ContinuationInvariant
import NoStepIndex.Examples.Contracts.PositiveCone
import NoStepIndex.Examples.Contracts.RelationalTests
import NoStepIndex.Examples.Contracts.SlotContract
import NoStepIndex.Examples.Contracts.Switch.Hart
import NoStepIndex.Examples.Contracts.Switch.FixedHandler
import NoStepIndex.Examples.Contracts.Switch.ReflectionRegistry
import NoStepIndex.Examples.Contracts.Switch.Instance
-- Examples: Static
import NoStepIndex.Examples.Static.LockStatic
import NoStepIndex.Examples.Static.TaskQueueStatic
import NoStepIndex.Examples.Static.TaskQueueLockStatic
import NoStepIndex.Examples.Static.LockHandle
import NoStepIndex.Examples.Static.NoUniversalTable
import NoStepIndex.Examples.Static.TaskQueueCompose
import NoStepIndex.Examples.Static.TaskQueueStaticClient
-- Examples: Tokens
import NoStepIndex.Examples.Tokens.ClosuresSpec
import NoStepIndex.Examples.Tokens.Closures
import NoStepIndex.Examples.Tokens.ClosuresClient
import NoStepIndex.Examples.Tokens.OneShot
import NoStepIndex.Examples.Tokens.SavedFn
import NoStepIndex.Examples.Tokens.TokenQueue
import NoStepIndex.Examples.Tokens.TokenQueueClient
import NoStepIndex.Examples.Tokens.TokenQueueSaved
import NoStepIndex.Examples.Tokens.Submit
import NoStepIndex.Examples.Tokens.TokenQueueTwo
-- Examples: Scoped
import NoStepIndex.Examples.Scoped.LockScoped
-- Examples: Kernel
import NoStepIndex.Examples.Kernel.Machine
import NoStepIndex.Examples.Kernel.Rules
import NoStepIndex.Examples.Kernel.Store
import NoStepIndex.Examples.Kernel.Sched
import NoStepIndex.Examples.Kernel.Boot
import NoStepIndex.Examples.Kernel.Coop
import NoStepIndex.Examples.Kernel.SwtchRoutine
import NoStepIndex.Examples.Kernel.CoopRoutine
import NoStepIndex.Examples.Kernel.Fork
import NoStepIndex.Examples.Kernel.LockSched
import NoStepIndex.Examples.Kernel.LockKernel
import NoStepIndex.Examples.Kernel.Preempt
import NoStepIndex.Examples.Kernel.Smoke

-- The core theory
-- The logic of upward-closed predicates on a resource algebra
import NoStepIndex.Core.Logic.Pred
import NoStepIndex.Core.Logic.Instance
import NoStepIndex.Core.Logic.Own
-- The resource algebra of the registries
import NoStepIndex.Core.Algebra.Cell
-- Fixed points: lattices, the logic, coinduction up to a closure, simulation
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
-- The program logic over an abstract registry and any decoder: the judgment relative to
-- hypotheses and an interface, linking, adequacy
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
-- The tower: the stratified model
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
-- The tower: the judgment at a level
import NoStepIndex.Core.Tower.WeakestPre
import NoStepIndex.Core.Tower.Adequacy
import NoStepIndex.Core.Tower.Compose
import NoStepIndex.Core.Tower.Level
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
-- Labels: recursive blocks, label signatures, saved propositions
import NoStepIndex.Lib.Labels.Block
import NoStepIndex.Lib.Labels.Signature
import NoStepIndex.Lib.Labels.Saved
-- Tokens: a registry of instance data, invariant families
import NoStepIndex.Lib.Tokens.RegCam
import NoStepIndex.Lib.Tokens.Tokens
import NoStepIndex.Lib.Tokens.TokensTower
import NoStepIndex.Lib.Tokens.InvFam
import NoStepIndex.Lib.Tokens.Adequacy
-- Stored judgments: the floor of a judgment, a judgment over a cut
import NoStepIndex.Lib.Stored.Judgment
-- Contracts: anchored fixed points of relational tests, descent
import NoStepIndex.Lib.Contracts.Antitone
import NoStepIndex.Lib.Contracts.Reflection
import NoStepIndex.Lib.Contracts.Descent
import NoStepIndex.Lib.Contracts.DescentTower
-- Knowledge: consistent knowledge, the licence of a knowledge, claims, the other libraries as its
-- instances
import NoStepIndex.Lib.Knowledge.Knowledge
import NoStepIndex.Lib.Knowledge.BIKnowledge
import NoStepIndex.Lib.Knowledge.Licence
import NoStepIndex.Lib.Knowledge.LicenceTower
import NoStepIndex.Lib.Knowledge.Claims
import NoStepIndex.Lib.Knowledge.ClaimsTotal
import NoStepIndex.Lib.Knowledge.ClaimsTower
import NoStepIndex.Lib.Knowledge.Instances
-- Scopes: the program logic over monotone predicates
import NoStepIndex.Lib.Scoped.Instance

-- The examples
-- Examples: Basics
import NoStepIndex.Examples.Basics.HeapLangBasic
import NoStepIndex.Examples.Basics.InvNotCovariant
import NoStepIndex.Examples.Basics.NegativeFixpoint
import NoStepIndex.Examples.Basics.Nested
import NoStepIndex.Examples.Basics.OrdinalHeap
import NoStepIndex.Examples.Basics.ProofMode
import NoStepIndex.Examples.Basics.Saved
-- Examples: Blocks
import NoStepIndex.Examples.Blocks.Calculations
import NoStepIndex.Examples.Blocks.Lookup
import NoStepIndex.Examples.Blocks.LabelSum
import NoStepIndex.Examples.Blocks.NodeInvariants
import NoStepIndex.Examples.Blocks.SameInvariantWP
import NoStepIndex.Examples.Blocks.WorldUpdate
-- Examples: Library
import NoStepIndex.Examples.Library.TaskQueueCode
import NoStepIndex.Examples.Library.Lock
import NoStepIndex.Examples.Library.LockedQueue
import NoStepIndex.Examples.Library.WithLock
import NoStepIndex.Examples.Library.ModifyOnWithLock
import NoStepIndex.Examples.Library.TaskQueue
import NoStepIndex.Examples.Library.TaskQueueClient
-- Examples: Claims
import NoStepIndex.Examples.Claims.StoredTask
import NoStepIndex.Examples.Claims.StoredTaskFlat
import NoStepIndex.Examples.Claims.StoredTaskTotal
import NoStepIndex.Examples.Claims.KnotFactorial
import NoStepIndex.Examples.Claims.TwoLevels
-- Examples: Compose
import NoStepIndex.Examples.Compose.MixedFixpoint
import NoStepIndex.Examples.Compose.TaskQueueLock
import NoStepIndex.Examples.Compose.TaskQueueWithLock
import NoStepIndex.Examples.Compose.TaskQueueWorlds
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
-- Examples: Floor
import NoStepIndex.Examples.Floor.StoredCodeFloor
import NoStepIndex.Examples.Floor.TaskQueueFloor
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
-- Examples: Scoped
import NoStepIndex.Examples.Scoped.LockScoped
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

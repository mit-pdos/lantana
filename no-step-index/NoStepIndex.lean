-- The model, its core
-- Fixed points: lattices, the logic
import NoStepIndex.Model.Order.Lattice
import NoStepIndex.Model.Order.BIFix
-- The logic of upward-closed predicates on a resource algebra
import NoStepIndex.Model.Logic.Pred
import NoStepIndex.Model.Logic.BI
import NoStepIndex.Model.Logic.Own
-- The stratified model: the tower of worlds
import NoStepIndex.Model.Tower.Rank
import NoStepIndex.Model.Tower.World
import NoStepIndex.Model.Tower.IProp
import NoStepIndex.Model.Tower.Fits
import NoStepIndex.Model.Tower.HasRank
import NoStepIndex.Model.Tower.Floor
import NoStepIndex.Model.Tower.FitsFix
-- Ghost state: ownership, components, names, labels and decoders
import NoStepIndex.Model.Ghost.Own
import NoStepIndex.Model.Ghost.In
import NoStepIndex.Model.Ghost.Base
import NoStepIndex.Model.Ghost.Named
import NoStepIndex.Model.Ghost.Labels
import NoStepIndex.Model.Ghost.Saved
-- Knowledge: what is known, robust knowledge, knowledge at a cut, in the logic, for a monotone
-- and a measured validity
import NoStepIndex.Model.Knowledge.Knowledge
import NoStepIndex.Model.Knowledge.Robust
import NoStepIndex.Model.Knowledge.Cut
import NoStepIndex.Model.Knowledge.BIKnowledge
import NoStepIndex.Model.Knowledge.Monotone
import NoStepIndex.Model.Knowledge.Measure

-- The model, its libraries
-- World satisfaction, the masked update and invariants over an abstract registry; the cell of a
-- name, and the registry on a flat world
import NoStepIndex.Model.Inv.Registry
import NoStepIndex.Model.Inv.NSet
import NoStepIndex.Model.Inv.WSat
import NoStepIndex.Model.Inv.FUpd
import NoStepIndex.Model.Inv.Invariants
import NoStepIndex.Model.Inv.Soundness
import NoStepIndex.Model.Inv.WorldOrder
import NoStepIndex.Model.Inv.Cell
import NoStepIndex.Model.Inv.Slots
import NoStepIndex.Model.Inv.Flat
-- Invariants in the tower: the registry as ghost state, the names below a rank, invariants, the
-- order of worlds
import NoStepIndex.Model.InvTower.Registry
import NoStepIndex.Model.InvTower.Below
import NoStepIndex.Model.InvTower.Invariants
import NoStepIndex.Model.InvTower.WorldOrder
-- Heap: the heap, its resource algebra, the heap in the tower
import NoStepIndex.Model.Heap.HeapCam
import NoStepIndex.Model.Heap.Heap
import NoStepIndex.Model.Heap.HeapTower

-- The model, where stratification meets consistent knowledge: what is known is stored in the
-- tower
import NoStepIndex.Model.Combined.Support

-- The program logic, its core
-- Coinduction up to a closure, the closing theorem
import NoStepIndex.ProgramLogic.Coinduction.GPaco
import NoStepIndex.ProgramLogic.Coinduction.Simulation
import NoStepIndex.ProgramLogic.Coinduction.Closing
-- The judgment relative to hypotheses and an interface, over an abstract registry and any
-- decoder: adequacy, the licence of a knowledge
import NoStepIndex.ProgramLogic.Judgment.Core
import NoStepIndex.ProgramLogic.Judgment.Iface
import NoStepIndex.ProgramLogic.Judgment.CallSpec
import NoStepIndex.ProgramLogic.Judgment.Closure
import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
import NoStepIndex.ProgramLogic.Judgment.Judgment
import NoStepIndex.ProgramLogic.Judgment.World
import NoStepIndex.ProgramLogic.Judgment.Call
import NoStepIndex.ProgramLogic.Judgment.Adequacy
import NoStepIndex.ProgramLogic.Judgment.Total.Adequacy
-- The judgment in the tower: weakest preconditions over the names below a rank, adequacy
import NoStepIndex.ProgramLogic.Ranks.WeakestPre
import NoStepIndex.ProgramLogic.Ranks.Adequacy

-- The program logic, its libraries
-- Knowledge, for programs: claims
import NoStepIndex.ProgramLogic.Knowledge.Claims
import NoStepIndex.ProgramLogic.Knowledge.ClaimsTotal
import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.ProgramLogic.Knowledge.Replacement

-- The program logic, where stratification meets consistent knowledge: claims in the tower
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

-- The instance: HeapLang, its adequacy
import NoStepIndex.HeapLang.Basic
import NoStepIndex.HeapLang.Laws
import NoStepIndex.HeapLang.Reshape
import NoStepIndex.HeapLang.Exec
import NoStepIndex.HeapLang.Total
import NoStepIndex.HeapLang.Tactics
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

-- The examples of the model
-- Examples: Limits (no proposition is a wand from itself; an update is neither monotone nor
-- antitone in its world)
import NoStepIndex.Examples.Model.Limits.NegativeFixpoint
import NoStepIndex.Examples.Model.Limits.WorldUpdate
-- Examples: Foundations (storage, by rank alone; two claims, by knowledge alone; what is known,
-- stored at its own rank, with no program)
import NoStepIndex.Examples.Model.Foundations.Storage
import NoStepIndex.Examples.Model.Foundations.TwoClaims
import NoStepIndex.Examples.Model.Foundations.StoredUpdate
-- Examples: Ghost
import NoStepIndex.Examples.Model.Ghost.Worlds
import NoStepIndex.Examples.Model.Ghost.BaseNames
import NoStepIndex.Examples.Model.Ghost.Saved
import NoStepIndex.Examples.Model.Ghost.OneShot
-- Examples: Ranks
import NoStepIndex.Examples.Model.Ranks.RankInference
import NoStepIndex.Examples.Model.Ranks.FloorProofMode

-- The examples of the program logic
-- Examples: Basics
import NoStepIndex.Examples.ProgramLogic.Basics.HeapLangBasic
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
import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueKnown
-- Examples: Knowledge
import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask
import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
import NoStepIndex.Examples.ProgramLogic.Knowledge.Replacement
-- Examples: Formula (contracts written as formulas: the world, a client at an abstract
-- signature, cells; the positions of a claim, a decorator moved along a polarity, a list of
-- cells; the client linked at a second assembly; the limits of the weakest precondition at what
-- is known, the import of a lower world, no rewriting under a handle)
import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Formula.Cells
import NoStepIndex.Examples.ProgramLogic.Formula.Positions
import NoStepIndex.Examples.ProgramLogic.Formula.Decorator
import NoStepIndex.Examples.ProgramLogic.Formula.CellList
import NoStepIndex.Examples.ProgramLogic.Formula.Link
import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown
import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnownCall
import NoStepIndex.Examples.ProgramLogic.Formula.NoSameRankImport
import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
import NoStepIndex.Examples.ProgramLogic.Formula.ImportReader
import NoStepIndex.Examples.ProgramLogic.Formula.NoRewriteUnderHandle
-- Examples: Modules (libraries verified apart: contracts, clients, providers, backends, links)
import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
import NoStepIndex.Examples.ProgramLogic.Modules.Registration
import NoStepIndex.Examples.ProgramLogic.Modules.Facade
import NoStepIndex.Examples.ProgramLogic.Modules.Application
import NoStepIndex.Examples.ProgramLogic.Modules.PumpBody
import NoStepIndex.Examples.ProgramLogic.Modules.CounterBody
import NoStepIndex.Examples.ProgramLogic.Modules.AdapterBody
import NoStepIndex.Examples.ProgramLogic.Modules.Providers
import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLink
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxLimit
import NoStepIndex.Examples.ProgramLogic.Modules.Queue
import NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration
import NoStepIndex.Examples.ProgramLogic.Modules.QueueLink

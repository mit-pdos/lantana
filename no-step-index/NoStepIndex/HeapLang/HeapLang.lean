import NoStepIndex.ProgramLogic.WeakestPre.Core
import NoStepIndex.ProgramLogic.WeakestPre.CallSpec
import NoStepIndex.ProgramLogic.WeakestPre.Step
import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
import NoStepIndex.ProgramLogic.WeakestPre.FUpdLe
import NoStepIndex.ProgramLogic.WeakestPre.Call
import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
import NoStepIndex.HeapLang.Basic
import NoStepIndex.HeapLang.Laws
import NoStepIndex.HeapLang.Reshape
import NoStepIndex.HeapLang.Total
import NoStepIndex.HeapLang.Tactics

/-! # HeapLang in the later-free program logic

The weakest preconditions of `ProgramLogic/WeakestPre/` at Iris-Lean's HeapLang, whose syntax,
semantics, evaluation contexts and `PureExec`/`Atomic` instances are reused as they are, over any
`PROP` with a registry and the heap interface `HeapG PROP Loc (Option Val)`. This file imports the
parts: the state interpretation, the heap laws, evaluation contexts by instance search, total
correctness and the tactics. -/

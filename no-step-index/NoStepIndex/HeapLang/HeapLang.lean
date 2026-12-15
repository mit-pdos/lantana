import NoStepIndex.ProgramLogic.Judgment.Core
import NoStepIndex.ProgramLogic.Judgment.CallSpec
import NoStepIndex.ProgramLogic.Judgment.Closure
import NoStepIndex.ProgramLogic.Judgment.Judgment
import NoStepIndex.ProgramLogic.Judgment.World
import NoStepIndex.ProgramLogic.Judgment.Call
import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
import NoStepIndex.HeapLang.Basic
import NoStepIndex.HeapLang.Laws
import NoStepIndex.HeapLang.Reshape
import NoStepIndex.HeapLang.Total
import NoStepIndex.HeapLang.Tactics

/-! # HeapLang in the later-free program logic

The judgments of `ProgramLogic/Judgment/` at Iris-Lean's HeapLang, whose syntax, semantics,
evaluation contexts and `PureExec`/`Atomic` instances are reused as they are, over any `PROP` with
a registry and the heap interface `HeapG PROP Loc (Option Val)`. This file imports the parts: the
state interpretation, the heap laws, evaluation contexts by instance search, total correctness
and the tactics. -/

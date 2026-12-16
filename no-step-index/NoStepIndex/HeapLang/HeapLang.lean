module

public import NoStepIndex.ProgramLogic.Judgment.Core
public import NoStepIndex.ProgramLogic.Judgment.CallSpec
public import NoStepIndex.ProgramLogic.Judgment.Closure
public import NoStepIndex.ProgramLogic.Judgment.Judgment
public import NoStepIndex.ProgramLogic.Judgment.World
public import NoStepIndex.ProgramLogic.Judgment.Call
public import NoStepIndex.ProgramLogic.Judgment.TotalJudgment
public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.HeapLang.Laws
public import NoStepIndex.HeapLang.Reshape
public import NoStepIndex.HeapLang.Total
public import NoStepIndex.HeapLang.Tactics

/-! # HeapLang in the later-free program logic

The judgments of `ProgramLogic/Judgment/` at Iris-Lean's HeapLang, whose syntax, semantics,
evaluation contexts and `PureExec`/`Atomic` instances are reused as they are, over any `PROP` with
a registry and the heap interface `HeapG PROP Loc (Option Val)`. This file imports the parts: the
state interpretation, the heap laws, evaluation contexts by instance search, total correctness
and the tactics. -/


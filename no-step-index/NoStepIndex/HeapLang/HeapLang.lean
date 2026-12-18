module

public import NoStepIndex.ProgramLogic.WeakestPre.Core
public import NoStepIndex.ProgramLogic.WeakestPre.CallSpec
public import NoStepIndex.ProgramLogic.WeakestPre.Step
public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation
public import NoStepIndex.ProgramLogic.WeakestPre.Call
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.HeapLang.Laws
public import NoStepIndex.HeapLang.Reshape
public import NoStepIndex.HeapLang.Total
public import NoStepIndex.HeapLang.Tactics

/-! # HeapLang in the later-free program logic

The weakest preconditions of `ProgramLogic/WeakestPre/` at Iris-Lean's HeapLang, whose syntax,
semantics, evaluation contexts and `PureExec`/`Atomic` instances are reused as they are, at the
tower's logic `IProp I B GF` with the ghost state of invariants and the heap interface
`HeapG (IProp I B GF) Loc (Option Val)`, under every bound. This file is the one import of the
examples: it imports the parts, the state interpretation, the heap laws, the evaluation contexts
found by instance search, total correctness and the tactics. Adequacy (`HeapLang/Adequacy.lean`)
fixes the base of the world, the heap and a first-order ghost state, and the rank of HeapLang's
program parameters, so it is imported apart. -/

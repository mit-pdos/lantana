import NoStepIndex.ProgramLogic.Judgment.Core
import NoStepIndex.ProgramLogic.Judgment.Iface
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
import NoStepIndex.HeapLang.Exec

/-! # HeapLang in the later-free program logic

The weakest preconditions of `ProgramLogic/Judgment/WeakestPre.lean` instantiated at Iris-Lean's HeapLang
(`Iris.HeapLang`: its syntax and notation `hl(...)`, its semantics, its evaluation contexts and
its `PureExec`/`Atomic` instances are reused as they are). The logic is generic: any `PROP` with
a registry (`Model/Inv/Registry.lean`) and the heap interface `HeapG PROP Loc (Option Val)`
(`Model/Heap/Heap.lean`). This file imports the parts:

* `HeapLang/Basic.lean`: the heap of a state as a function (`heapOf`), the program
  interface `heapLangProgramG` (the state interpretation is `heapInterp (heapOf σ)`, the
  postcondition of forked threads is `True`), and the points-to notation.
* `HeapLang/Laws.lean`: the primitive laws, proved once for any pre-fixed point of the
  step functional (`wpPre_fp_*`) and stated for `gwp` at any interface and at all hypotheses
  (`gwp_alloc`, `gwp_load`, `gwp_store`, `gwp_free`, `gwp_xchg`, `gwp_faa`, `gwp_cmpXchg_fail`,
  `gwp_cmpXchg_suc`, `gwp_fork`), with no later; the fork in an evaluation context after which
  the guarded hypothesis is usable at once (`gwp_fork_ctx`), by which a forked thread enters the
  coinduction hypothesis.
* `HeapLang/Reshape.lean`: evaluation contexts by instance search (`Reshape e ctx r`, `r`
  the first subexpression to be evaluated that is not a value), and at the first redex, bind
  (`gwp_bind_reshape`, `pwp_bind_reshape`), pure steps (`gwp_pure_reshape`, `pwp_pure_reshape`,
  `pwp_pure_reshape_coind`), the β-step of a named function (`gwp_rec_reshape`,
  `pwp_rec_reshape`, `pwp_rec_reshape_coind`) and a fork (`pwp_fork_hyp_reshape`).
* `HeapLang/Total.lean`: the same laws for the total weakest precondition `twp`
  (`twp_alloc`, …, `twp_bind_reshape`, `twp_pure_reshape`, `twp_rec_reshape`, `twp_seq`).
* `HeapLang/Tactics.lean`: the tactics of the proof mode, for `pwp`, `gwp` and `twp`
  goals alike (`hl_pure`, `hl_pures`, `hl_rec`, `hl_rec_release`, `hl_bind`, `hl_value`,
  `hl_pures_to_closure`, with the normalisation `hl_norm` and its lemmas in `HeapLangSimp`), and
  sequencing (`gwp_seq`, `pwp_seq`).
* `HeapLang/Exec.lean`: helpers about concrete executions, for the examples that feed
  one to adequacy (`cellState`, `erasedSteps_of_baseStep`, `erasedStep_of_baseStep_reshape`).

How to step through a program: `hl_pures` until the next redex is not pure (`hl_rec` first at a
call of a named function); then `hl_bind`, and apply the law of the redex
(`iapply gwp_load $$ Hl`, …), introducing what its continuation gives; at an atomic redex,
invariants are opened with `imod inv_acc …` before the law and closed in its continuation
(`Model/Inv/Invariants.lean`); at a value, `hl_value`. Which rule keeps the coinduction hypothesis:
the `gwp` rules keep the hypotheses of the goal (`gwp_bind`, `gwp_seq`, the heap laws), and after
a step the guarded hypothesis is usable at once (`gwp_pure_reshape`, `gwp_rec_reshape`,
`gwp_fork_ctx`); the `pwp` forms of bind and sequencing (`pwp_bind`, `pwp_bind_reshape`,
`pwp_seq`) put the bound expression at the empty hypothesis `⊥`, for an expression proved by a
specification at `⊥`. -/

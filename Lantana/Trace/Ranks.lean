/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Ranks
public import Lantana.Trace.Ranks.Guarantee
public import Lantana.Trace.Ranks.GuaranteeRules
public import Lantana.Trace.Ranks.TemporalFormula
public import Lantana.Trace.Ranks.TemporalFormulaRules
public import Lantana.Trace.Ranks.TemporalFormulaRun
public import Lantana.Trace.Ranks.GuaranteeInfer
public import Lantana.Trace.Ranks.GuaranteeRec
public import Lantana.Trace.Ranks.GuaranteeSaved
public import Lantana.Trace.Ranks.Adequacy.Temporal
public import Lantana.Trace.Ranks.Adequacy.Safety
public import Lantana.Trace.Ranks.CrashRegistry
public import Lantana.Trace.Ranks.AtWorld

/-! # The trace layer at the ranks of the tower

The forms of the trace layer at the rank of their content: the short guarantee `P ⊨ₜ G`, the
temporal formulas `alwaysI`, `untilI`, `finallyI` and `untilIDone` with their rules, ranks and
guarantees, the inference instances that compare ranks, saved guarantees, the adequacy theorems
with a resource of a rank, and the crash registry of a ranked group; and the classes of the
trace layer and its adequacy theorems at a world (`AtWorld`). -/

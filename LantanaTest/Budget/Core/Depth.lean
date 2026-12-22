/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Depth

/-! # Tests of the depth tactics

A depth is found in a list written out, is below the inner depth and the depth of a function
that calls it, and the inner depth is below the latter. See `Lantana/Budget/Core/Depth.lean`. -/

namespace LantanaTest.Budget.Depth

open Lantana

example (d e f : Depth) : e ∈ [d, e, f] := by depth_mem
example (d e f : Depth) : f < Depth.inner [d, e, f] := by depth_lt
example (d e : Depth) : e < Depth.above [d, e] := by depth_lt
example (d e : Depth) : Depth.inner [d, e] < Depth.above [d, e] := by depth_lt
example (d e : Depth) : d ≤ Depth.above [d, e] := by depth_le

end LantanaTest.Budget.Depth

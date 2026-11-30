/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.CrashRegistry.Basic
public import LantanaTest.CrashRegistry.Operations

/-! The crash registry: a small group allocated, registered, opened and closed, its guarantee,
the layer lookup, lent children, the nodes in the shape of the forest rule, and the rules on an
until's share and persistent part (`Basic`); the members' operations, with `Obl.new`, `Obl.move`
and `Th.terminate` between or after them, and a promise made in a registered registry
(`Operations`). -/

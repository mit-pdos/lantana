/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Trace.CrashRegistry.Basic
public import LantanaTest.Trace.CrashRegistry.Operations
public import LantanaTest.Trace.CrashRegistry.Crash

/-! The crash registry: a small group allocated, registered, opened and closed, its guarantee,
the layer lookup, lent children, the nodes in the shape of the forest rule, and the rules on an
until's share and persistent part (`Basic`); the members' operations, with `Obl.new`, `Obl.move`
and `Th.terminate` between or after them, and a promise made in a registered registry
(`Operations`); the crash of a group, on its own and on the tail of a crashing step, and the
response property from the registry's reading (`Crash`). -/

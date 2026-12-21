/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Syntax
public import Lantana.HeapLang.Semantics
public import Lantana.HeapLang.Notation
public import Lantana.HeapLang.Instances
public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.HeapLang.Fairness
public import Lantana.HeapLang.TemporalLaws
public import Lantana.HeapLang.ProofMode
public import Lantana.HeapLang.Ranks
public import Lantana.HeapLang.Adequacy

/-! # HeapLang

Lantana's HeapLang, a fork of Iris-Lean's HeapLang with labels and `chooseNat`, without
prophecies and events: its syntax and semantics, the state predicates that the atoms of temporal
properties observe, its program logic and fair choices over the common interface, its step
tactics, and the ranks of its assertions in the tower. See `docs/program-logic.md`, §4.
-/

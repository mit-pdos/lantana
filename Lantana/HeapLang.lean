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

/-! # HeapLang

Lantana's HeapLang (Rocq `lantana_heap_lang/`), a fork of Iris-Lean's HeapLang (its syntax
differs) with labels and `chooseNat`, without prophecies and observations, and with the state
predicates that the atoms of temporal properties observe. `Instances` makes it an Iris-Lean
`EctxItemLanguage` with `Obs := Empty`. `PrimitiveLaws` and `TemporalLaws` are the program
logic: the ghost state, the step laws and the state facts; `Fairness` has the fairness
assumptions that a program declares (`ChoiceAssumptions`); `ProofMode` has the tactics
`lwp_pure`, `lwp_bind` and `lwp_expr_simp`.
-/

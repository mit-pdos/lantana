/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.Foundations
public import Lantana.Examples.Events
public import Lantana.Examples.CrashWorker
public import Lantana.Examples.CrashGroup

/-! # Examples of the two foundations and of small languages

Developments at one world, each with closed theorems: the two foundations and their meeting
(`Foundations/`, over HeapLang), a language whose steps emit events (`Events/`), a worker that
crashes and is revived (`CrashWorker/`), and a group of workers that one step crashes together,
on the crash registry (`CrashGroup/`). The examples of HeapLang alone are in
`Lantana/HeapLang/Examples/`. -/

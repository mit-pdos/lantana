/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.Events
public import Lantana.Examples.CrashWorker
public import Lantana.Examples.CrashGroup

/-! # Examples of small languages

Developments over the general layer, with no signature or notation of their own, each closed
once at the standard core: a language whose steps emit events (`Events/`), a worker that
crashes and is revived (`CrashWorker/`), and a group of workers that crash together, on the crash
registry (`CrashGroup/`). The examples of HeapLang are in `Lantana/HeapLang/Examples/`. -/

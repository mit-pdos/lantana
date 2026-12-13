/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.ProgramLogic.Ranks.AtWorld

/-! # HeapLang's ghost state at a world

`HeapStateGS GF` (the heap and the thread map) and `HeapGS GF` (with the temporal layer at the
levels of the world), the forms at a world of `HeapLang.HeapStateGS_gen` and
`HeapLang.HeapGS_gen`. -/

@[expose] public section

namespace Lantana.HeapLang

universe u

/-- HeapLang's heap and thread map, at a world. -/
abbrev HeapStateGS (GF : WorldSig.{u}) := HeapStateGS_gen GF.G

/-- HeapLang's ghost state, at a world. -/
abbrev HeapGS (GF : WorldSig.{u}) := HeapGS_gen GF.I GF.G

end Lantana.HeapLang

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.ProgramLogic.Ranks.AtWorld

/-! # HeapLang's ghost state at a world

`HeapStateGS GF` (the heap and the thread map) and `HeapGS GF` (with the temporal layer at the
levels of the world), exported beside `HeapLang.HeapStateGS` and `HeapLang.HeapGS`. -/

@[expose] public section

namespace Lantana.World

universe u

/-- HeapLang's heap and thread map, at a world. -/
abbrev HeapStateGS (GF : WorldSig.{u}) := HeapLang.HeapStateGS GF.G

/-- HeapLang's ghost state, at a world. -/
abbrev HeapGS (GF : WorldSig.{u}) := HeapLang.HeapGS GF.I GF.G

end Lantana.World

namespace Lantana.HeapLang

export Lantana.World (HeapStateGS HeapGS)

end Lantana.HeapLang

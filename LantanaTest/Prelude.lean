/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude

/-! # Tests of the prelude

Lists of sets, and a prefix of a list at an index.
See `Lantana/Prelude/`. -/

namespace LantanaTest.Prelude

open Iris Lantana

/-! ## Lists of sets -/

example {S A : Type} [Iris.Std.LawfulSet S A] (L : List S) (B : S) (h : DisjointList L)
    (hB : unionList L ## B) :
    DisjointList (L ++ [B]) := by
  refine disjointList_append_disjoint_iff.mpr ⟨h, disjointList_singleton B, ?_⟩
  rwa [unionList_singleton]

/-! ## Lists -/

example : ([1, 2, 3] : List Nat)[1]? = some 2 :=
  (show [1, 2] <+: [1, 2, 3] from ⟨[3], rfl⟩).getElem?_eq_some rfl

end LantanaTest.Prelude

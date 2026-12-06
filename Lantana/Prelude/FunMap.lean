/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Iris.Std.HeapInstances

/-! # Functions as partial maps

`FunMap K V`, the functions `K → Option V` read as partial maps: Iris-Lean's `insert`, `delete`
and `∅` elaborate on it, and `FunMap.insert_apply`, `FunMap.delete_apply` and `FunMap.empty_apply`
say what they are at a key. -/

@[expose] public section

namespace Lantana

open Iris.Std

/-- Functions `K → Option V` as partial maps (Iris-Lean's `PartialMap` instance), under a name
on which `insert` and `delete` elaborate. -/
abbrev FunMap (K V : Type _) := K → Option V

namespace FunMap

variable {K V : Type _}

theorem empty_apply (k : K) : (∅ : FunMap K V) k = none := rfl

theorem insert_apply [DecidableEq K] (m : FunMap K V) (k : K) (v : V) (k' : K) :
    (insert m k v : FunMap K V) k' = if k = k' then some v else m k' := rfl

theorem delete_apply [DecidableEq K] (m : FunMap K V) (k k' : K) :
    (delete m k : FunMap K V) k' = if k = k' then none else m k' := rfl

end FunMap

end Lantana

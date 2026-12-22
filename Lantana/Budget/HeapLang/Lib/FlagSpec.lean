/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.FlagSpec
public import Lantana.Budget.HeapLang.Lib.FlagStable

/-! # What a client knows of a flag, paid by units

`FlagSpec.Budgeted F` holds of a flag `F : FlagSpec S flagTr tokenTr` when `Flag.init`,
`Flag.set` and `Flag.wait` meet, for the handle `F.isFlag` and the token `F.flagTk`, the
specifications of `Flag.Budgeted`: a unit of the depth of the function for each obligation of the
bill in place of fuel of a measure. A `FlagSpec` fixes the programs, and a depth is a property of
a program's calls, so the depths are those of `Flag.Budgeted` (`Flag.Budgeted.initDepth`,
`Flag.Budgeted.setDepth`, `Flag.Budgeted.waitDepth`) for every flag: a client over any flag takes
`F` and `FlagSpec.Budgeted F` and its own depth is a constant above them. The handle, the token,
their codes, guarantees and allocation are those of `F`. The flag and the stable flag meet the
specifications (`Flag.Budgeted.spec`, `FlagStable.Budgeted.spec`), so a client stated over `F`
and `FlagSpec.Budgeted F` is proved once for both.

## Main statements
`FlagSpec.Budgeted`, `Flag.Budgeted.spec`, `FlagStable.Budgeted.spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang
open Iris Iris.BI NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.Flag.Budgeted (initDepth setDepth waitDepth)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp

/-- The specifications of `Flag.init`, `Flag.set` and `Flag.wait` for the flag `F`, paid by a unit
of the depth of each function in fuel of any layer `L`, above the flag's for `Flag.wait`. -/
structure FlagSpec.Budgeted {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : FlagSpec S flagTr tokenTr) : Prop where
  /-- `Flag.init` makes a flag on a new obligation `k` of the parent `p`, which carries a unit of
  the depth `d` at its layer. -/
  init_spec (L : Layer) (i : ThreadId) (D : OblIds) (ℓ : Layer) (d : Depth) (p : Parent)
    (K D' : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L initDepth ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p D' }}
      hl(v(&Flag.init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i D ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D'.insert k) ∗ oblKids k ∅ ∗ Budget.unit {k} ℓ d ∗ F.flagTk l k ∗
        F.isFlag l k ℓ }}
  /-- `Flag.init` when the new obligation is a child of the calling thread. -/
  init_thread_spec (L : Layer) (i : ThreadId) (D : OblIds) (ℓ : Layer) (d : Depth) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L initDepth ∗ thKids i K }}
      hl(v(&Flag.init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i (D.insert k) ∗ ⌜k ∉ K⌝ ∗
        thKids i (K.insert k) ∗ oblKids k ∅ ∗ Budget.unit {k} ℓ d ∗ F.flagTk l k ∗
        F.isFlag l k ℓ }}
  /-- `Flag.set` sets the flag and discharges `k`, a child of the parent `p` with no children of
  its own. -/
  set_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        F.flagTk l k ∗ F.isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}
  /-- `Flag.set` may be stored bare: the triple claim of `set_spec`, at every thread, is known. -/
  set_known (L : Layer) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds) :
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ Budget.unit D L setDepth ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ F.flagTk l k ∗ F.isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }})
  /-- `Flag.wait` returns `1` with `k` discharged; the caller's units are at a layer above the
  witness layer `ℓ`. -/
  wait_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (h : ℓ < L) :
    l{{ thCarriers i D ∗ Budget.unit D L waitDepth ∗ F.isFlag l k ℓ }}
      hl(v(&Flag.wait) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }}

variable {S : Sig}

/-- The flag of `Lantana.HeapLang.Flag` meets the specifications paid by units. -/
theorem Flag.Budgeted.spec : FlagSpec.Budgeted (Flag.spec (S := S)) where
  init_spec := Flag.Budgeted.init_spec
  init_thread_spec := Flag.Budgeted.init_thread_spec
  set_spec := Flag.Budgeted.set_spec
  set_known := Flag.Budgeted.set_known
  wait_spec := Flag.Budgeted.wait_spec

/-- The stable flag of `Lantana.HeapLang.FlagStable` meets the specifications paid by units. -/
theorem FlagStable.Budgeted.spec : FlagSpec.Budgeted (FlagStable.spec (S := S)) where
  init_spec := FlagStable.Budgeted.init_spec
  init_thread_spec := FlagStable.Budgeted.init_thread_spec
  set_spec := FlagStable.Budgeted.set_spec
  set_known := FlagStable.Budgeted.set_known
  wait_spec := FlagStable.Budgeted.wait_spec

end Lantana.HeapLang

end

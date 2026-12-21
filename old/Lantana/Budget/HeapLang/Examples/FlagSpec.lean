/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagSpec
public import Lantana.Budget.HeapLang.Examples.FlagStable

/-! # What a client knows of a flag, with units

`FlagSpec.Budgeted F` holds of a flag `F : FlagSpec GF flagTr tokenTr` when `Flag.init`,
`Flag.set` and `Flag.wait` meet the specifications of `Flag.Budgeted` for `F.isFlag` and
`F.flagTk`: `Budget.unit` in place of a measure, at the depths of `Flag.Budgeted`. The flag and
the stable flag meet them (`Flag.Budgeted.spec`, `FlagStable.Budgeted.spec`), so a budgeted client
stated over `F` and `FlagSpec.Budgeted F` is proved once for both. See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (init set wait v1)
open Lantana.HeapLang.Examples.Flag.Budgeted (initDepth setDepth waitDepth)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The specifications of `Flag.Budgeted` for the flag `F`. -/
structure FlagSpec.Budgeted {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
    [FairChoices Idx] {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : FlagSpec GF flagTr tokenTr) : Prop where
  init_spec (L : Layer) (i : ThreadId) (G : OblIds) (p : Parent)
      (K B : OblIds) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p B }}}
        hl(v(&init) #()) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#x); threadExpr i C hl(#x) ∗
        thCarriers i G ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ 1 ∗
        F.flagTk x k ∗ F.isFlag x k ℓ }}}
  set_spec (L : Layer) (i : ThreadId) (l : Loc) (G : OblIds)
      (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
          Budget.unit G L setDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ F.flagTk l k ∗ F.isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}}
  set_thread_spec (L : Layer) (i : ThreadId) (l : Loc) (G : OblIds)
      (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L setDepth ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          F.flagTk l k ∗ F.isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}}
  wait_spec (L : Layer) (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
      (ℓ : Layer) (h : ℓ < L) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
          Budget.unit G L waitDepth ∗ F.isFlag l k ℓ }}}
        hl(v(&wait) #l) @ i
      l{{{ RET v1; threadExpr i C hl(#1) ∗ thCarriers i G ∗
        Obl.discharged k }}}

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

theorem Flag.Budgeted.spec : FlagSpec.Budgeted (Flag.spec (GF := GF)) :=
  ⟨Flag.Budgeted.init_spec, Flag.Budgeted.set_spec, Flag.Budgeted.set_thread_spec,
    Flag.Budgeted.wait_spec⟩

theorem FlagStable.Budgeted.spec : FlagSpec.Budgeted (FlagStable.spec (GF := GF)) :=
  ⟨FlagStable.Budgeted.init_spec, FlagStable.Budgeted.set_spec,
    FlagStable.Budgeted.set_thread_spec, FlagStable.Budgeted.wait_spec⟩

end Lantana.HeapLang.Examples

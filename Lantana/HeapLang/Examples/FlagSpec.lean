/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagStable

/-! # What a client knows of a flag

`FlagSpec` is a flag as its clients use it: the flag `isFlag` and the setter's token `flagTk`,
their ranks, their guarantees, and the specifications of `Flag.init`, `Flag.set` and `Flag.wait`
with the statements of `Lantana.HeapLang.Examples.Flag`. The flag of that file and the stable
flag of `Lantana.HeapLang.Examples.FlagStable` are its two values, `Flag.spec` and
`FlagStable.spec`; a client stated over a `FlagSpec` (`Lantana.HeapLang.Examples.FlagClient`) is
proved once for both. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (init set wait v0 v1 pointsToSpec)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- A flag at the world `GF`: the flag `isFlag l k ℓ` on the obligation `k` with witness layer
`ℓ`, persistent and at the rank above that of the setter's token `flagTk l k`; the two guarantee
the two trace properties at `l` that index the structure. -/
structure FlagSpec (GF : WorldSig) {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
    [FairChoices Idx] (flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)) where
  /-- The rank of the setter's token. -/
  rank : GF.I
  /-- The flag at `l`, set by discharging the obligation `k` of witness layer `ℓ`. -/
  isFlag : Loc → OblId → Layer → IProp GF
  /-- The setter's token: the right to set the flag at `l` and so discharge `k`. -/
  flagTk : Loc → OblId → IProp GF
  /-- The flag has the rank above the token's. -/
  isFlag_hasRank (l : Loc) (k : OblId) (ℓ : Layer) : HasRank (isFlag l k ℓ) (Rank.succ rank)
  /-- The token has the rank `rank`. -/
  flagTk_hasRank (l : Loc) (k : OblId) : HasRank (flagTk l k) rank
  /-- The flag is persistent. -/
  isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) : Persistent (isFlag l k ℓ)
  /-- The flag guarantees `flagTr l`. -/
  guarOfAt_isFlag (l : Loc) (k : OblId) (ℓ : Layer) {s : GF.I} [RankLe (Rank.succ rank) s] :
    GuarOfAt s (isFlag l k ℓ) (flagTr l)
  /-- The token guarantees `tokenTr l`. -/
  guarOfAt_flagTk (l : Loc) (k : OblId) {s : GF.I} [RankLe rank s] :
    GuarOfAt s (flagTk l k) (tokenTr l)
  /-- A flag on `l ↦ 0`, with its token, on a new obligation below `p`. -/
  isFlag_init (E : CoPset) (l : Loc) (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    (Par.le p ℓ : IProp GF) ⊢ l ↦ some v0 -∗ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ flagTk l k ∗ isFlag l k ℓ
  /-- `init ()` allocates a flag, with its token, on a new obligation below `p`. -/
  init_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (p : Parent)
    (K B : OblIds) (ℓ : Layer) (m : Measure) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p B }}}
        hl(v(&init) #()) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#x); threadExpr i C hl(#x) ∗
        thCarriers i G ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ m ∗
        flagTk x k ∗ isFlag x k ℓ }}}
  /-- `set l` sets the flag and discharges `k`, a child of `p`. -/
  set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}}
  /-- `set l` sets the flag and discharges `k`, a child of the calling thread. -/
  set_thread_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds)
    (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}}
  /-- `wait l` returns `1` once `k` is discharged; the caller's fuel is at the layer above the
  flag's witness layer `ℓ`. -/
  wait_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
    (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}}
        hl(v(&wait) #l) @ i
      l{{{ RET v1; threadExpr i C hl(#1) ∗ thCarriers i G ∗
        Obl.discharged k }}}

attribute [instance] FlagSpec.isFlag_hasRank FlagSpec.flagTk_hasRank FlagSpec.isFlag_persistent
  FlagSpec.guarOfAt_isFlag FlagSpec.guarOfAt_flagTk

/-- The guarantee of the setter's token of `Flag`: `0` until `1`. -/
abbrev Flag.tokenTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  pointsToSpec l v0 Uₜ pointsToSpec l v1

/-- The guarantee of the setter's token of `FlagStable`: `0` until always `1`. -/
abbrev FlagStable.tokenTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  pointsToSpec l v0 Uₜ □ₜ pointsToSpec l v1

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

/-- The flag of `Lantana.HeapLang.Examples.Flag`. -/
abbrev Flag.spec : FlagSpec GF Flag.flagTrSpec Flag.tokenTrSpec where
  rank := Rank.succ Rank.zero
  isFlag := Flag.isFlag
  flagTk := Flag.flagTk
  isFlag_hasRank := Flag.isFlag_hasRank
  flagTk_hasRank := Flag.flagTk_hasRank
  isFlag_persistent := Flag.isFlag_persistent
  guarOfAt_isFlag := Flag.guarOfAt_isFlag
  guarOfAt_flagTk := Flag.guarOfAt_flagTk
  isFlag_init := Flag.isFlag_init
  init_spec := Flag.init_spec
  set_spec := Flag.set_spec
  set_thread_spec := Flag.set_thread_spec
  wait_spec := Flag.wait_spec

/-- The stable flag of `Lantana.HeapLang.Examples.FlagStable`. -/
abbrev FlagStable.spec : FlagSpec GF FlagStable.flagTrSpec FlagStable.tokenTrSpec where
  rank := Rank.succ (Rank.succ Rank.zero)
  isFlag := FlagStable.isFlag
  flagTk := FlagStable.flagTk
  isFlag_hasRank := FlagStable.isFlag_hasRank
  flagTk_hasRank := FlagStable.flagTk_hasRank
  isFlag_persistent := FlagStable.isFlag_persistent
  guarOfAt_isFlag := FlagStable.guarOfAt_isFlag
  guarOfAt_flagTk := FlagStable.guarOfAt_flagTk
  isFlag_init := FlagStable.isFlag_init
  init_spec := FlagStable.init_spec
  set_spec := FlagStable.set_spec
  set_thread_spec := FlagStable.set_thread_spec
  wait_spec := FlagStable.wait_spec

end Lantana.HeapLang.Examples

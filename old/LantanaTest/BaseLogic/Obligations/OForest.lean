/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Trace.Cameras

/-! # Tests of the obligation forest

At the closed world of `LantanaTest.Trace.Cameras`: the allocation of `osat` and `oforest`, and
the life of a thread with one obligation below it: allocation, a step of the thread, discharge,
termination.
See `Lantana/BaseLogic/Obligations/OForest.lean`. -/

namespace LantanaTest.BaseLogic.Obligations.OForest

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model

/-- The closed world. -/
noncomputable abbrev TestGF : WorldSig := Trace.Cameras.modelSig Empty Empty Empty Empty

/-! ## Allocation -/

example (crashed : ThreadId → Prop) : ⊢@{IProp TestGF} |==> ∃ _ : OSatGS TestGF,
    ∃ _ : OForestGS TestGF, osat ∅ ∗ oforest ∅ 0 crashed := by
  imod osat_alloc with ⟨%GS, Hs⟩
  imod @oforest_alloc _ _ _ GS _ crashed with ⟨%GF, Hf⟩
  imodintro
  iexists GS, GF
  iframe

section
variable [OSatGS TestGF] [OForestGS TestGF] {crashed : ThreadId → Prop}

/-- Two new threads, not crashed, each without children and with an empty bill. -/
example (Ω : Obligations) (h₀ : ¬crashed 0) (h₁ : ¬crashed 1) :
    oforest Ω 0 crashed ⊢@{IProp TestGF} |==>
    (oforest Ω 2 crashed ∗ OForest.kids (.thread 0) ∅ ∗ OForest.bill 0 ∅ ∗
      OForest.kids (.thread 1) ∅ ∗ OForest.bill 1 ∅) := by
  iintro Hf
  imod oforest_alloc_threads Ω 0 2 $$ Hf with ⟨Hf, Hl⟩
  rw [show List.range' 0 2 = [0, 1] from rfl]
  icases BigSepL.bigSepL_cons.mp $$ Hl with ⟨⟨Hn₀, HB₀⟩, Hl⟩
  icases BigSepL.bigSepL_cons.mp $$ Hl with ⟨⟨Hn₁, HB₁⟩, -⟩
  icases Hn₀ $$ %h₀ with ⟨-, Hk₀⟩
  icases Hn₁ $$ %h₁ with ⟨-, Hk₁⟩
  imodintro
  iframe

/-- A new thread, not crashed, with a new obligation below it, in its bill. -/
example (Ω : Obligations) (tc : Nat) (hcr : ¬crashed tc) :
    osat Ω ∗ oforest Ω tc crashed ⊢@{IProp TestGF} |==>
      (osat (insert Ω Ω.fresh (.assigned 1 tc)) ∗ oforest (insert Ω Ω.fresh (.assigned 1 tc))
        (tc + 1) crashed ∗ OForest.kids (.thread tc) ({Ω.fresh} ∪ ∅) ∗
        OForest.bill tc ({Ω.fresh} ∪ ∅) ∗ OForest.kids (.obl Ω.fresh) ∅) := by
  iintro ⟨Hs, Hf⟩
  imod oforest_alloc_thread Ω tc $$ Hf with ⟨Hf, Hn, HB⟩
  icases Hn $$ %hcr with ⟨-, Hk⟩
  imod osat_alloc_obl_assigned (NatMap.get?_fresh Ω) (1 : Ordinal.{1}) tc $$ Hs
    with ⟨Hs, #Hb, -, -, -, -⟩
  imod oforest_alloc_obl (p := .thread tc) (NatMap.get?_fresh Ω) rfl Ordinal.le_rfl ∅
    $$ [$Hf $Hk $HB $Hb //] with ⟨Hf, -, Hk, HB, Hkk⟩
  imodintro
  iframe

/-- The life of a thread with one obligation (fuel `1`): allocation, a step of the thread (the
obligation burns its unit), discharge, termination. -/
example (Ω : Obligations) (tc : Nat) (hcr : ¬crashed tc) :
    osat Ω ∗ oforest Ω tc crashed ⊢@{IProp TestGF} |==> ∃ Ω', osat Ω' ∗
      oforest Ω' (tc + 1) crashed ∗
      OForest.done tc := by
  have hsing : ({Ω.fresh} ∪ ∅ : OblIds) = {Ω.fresh} :=
    LawfulSet.ext fun x => by
      rw [LawfulSet.mem_union]
      exact ⟨fun h => h.resolve_right LawfulSet.mem_empty, .inl⟩
  have hset : (({Ω.fresh} : OblIds) \ {Ω.fresh}) = ∅ :=
    LawfulSet.ext fun x => by
      rw [LawfulSet.mem_diff]
      exact ⟨fun h => (h.2 h.1).elim, fun h => (LawfulSet.mem_empty h).elim⟩
  have hk : Ω.fresh ∈ ({Ω.fresh} : OblIds) := LawfulSet.mem_singleton.2 rfl
  iintro ⟨Hs, Hf⟩
  imod oforest_alloc_thread Ω tc $$ Hf with ⟨Hf, Hn, HB⟩
  icases Hn $$ %hcr with ⟨He, Hk⟩
  imod osat_alloc_obl_assigned (NatMap.get?_fresh Ω) (1 : Ordinal.{1}) tc $$ Hs
    with ⟨Hs, #Hb, -, Ha, Hu, -⟩
  imod oforest_alloc_obl (p := .thread tc) (NatMap.get?_fresh Ω) rfl Ordinal.le_rfl ∅
    $$ [$Hf $Hk $HB $Hb //] with ⟨Hf, -, Hk, HB, Hkk⟩
  rw [hsing]
  ihave Hus : [∗set] x ∈ ({Ω.fresh} : OblIds), ∃ c, ⌜0 < c⌝ ∗ OSat.fuel x c $$ [Hu]
  · iapply BigSepS.bigSepS_singleton.mpr
    iexists 1
    iframe Hu
    ipureintro
    exact Ordinal.zero_lt_one
  imod oforest_osat_step _ _ tc _ $$ [$Hs $Hf $HB $Hus] with ⟨%Ω₂, -, Hs, Hf, -⟩
  imod osat_discharge _ _ $$ [$Hs $Ha] with ⟨Hs, -, -⟩
  imod oforest_discharge_obl hk $$ [$Hf $Hk $Hkk] with ⟨Hf, Hk⟩
  rw [hset]
  imod oforest_exec_to_done _ _ tc $$ [$Hf $He $Hk] with ⟨Hf, Hd⟩
  imodintro
  iexists _
  iframe

/-- A terminated thread owns no obligation. -/
example (Ω : Obligations) (tc : Nat) (k : OblId) (a : Fuel) (hk : get? Ω k = some (.assigned a 0)) :
    oforest Ω tc crashed ∗ OForest.done 0 ⊢@{IProp TestGF} False :=
  oforest_assigned_done_false hk

end

end LantanaTest.BaseLogic.Obligations.OForest

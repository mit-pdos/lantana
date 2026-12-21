/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World
public import Lantana.Model.Ghost.OForestSteps

/-! # Tests of the obligation forest

At the base of `LantanaTest/Model/World.lean`: `osat` and `oforest` from the initial resources of
a run, and the life of a thread with one obligation below it: allocation, a step of the thread,
discharge, termination. See `Lantana/Model/Ghost/OForest.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Model.Ghost.OForest

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal Lantana Lantana.Model
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {crashed : ThreadId → Prop}

/-! ## The initial state -/

/-- The initial resources of a run give the invariants of no obligation and of the empty
forest. -/
example : ∃ b : Base, ✓ b ∧ ((ownBase b : iProp Base GF) ⊢ osat ∅ ∗ oforest ∅ 0 crashed) := by
  obtain ⟨b, hb, hinit⟩ := exists_model_init (B := Base) (GF := GF) 0
  refine ⟨b, hb, hinit.trans ?_⟩
  iintro ⟨⟨HS, HN⟩, -, ⟨HK, HT, HC⟩, -, -⟩
  isplitl [HS HN]
  · iapply osat_init
    unfold OSat.stateAuth OSat.namesAuth
    iframe HS HN
  · iapply oforest_init
    unfold OForest.kidsAuth OForest.statusAuth OForest.billAuth
    iframe HK HT HC

/-- The forest invariant has the least rank: an invariant of any rank stores it. -/
example (Ω : Obligations) (tc : Nat) :
    HasRank (oforest Ω tc crashed : iProp Base GF) Rank.zero :=
  inferInstance

/-! ## Threads and obligations -/

/-- Two new threads, not crashed, each without children and with an empty bill. -/
example (Ω : Obligations) (h₀ : ¬crashed 0) (h₁ : ¬crashed 1) :
    oforest Ω 0 crashed ⊢@{iProp Base GF} |==>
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
    osat Ω ∗ oforest Ω tc crashed ⊢@{iProp Base GF} |==>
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
    osat Ω ∗ oforest Ω tc crashed ⊢@{iProp Base GF} |==> ∃ Ω', osat Ω' ∗
      oforest Ω' (tc + 1) crashed ∗ OForest.done tc := by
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
example (Ω : Obligations) (tc : Nat) (k : OblId) (a : Fuel)
    (hk : get? Ω k = some (.assigned a 0)) :
    oforest Ω tc crashed ∗ OForest.done 0 ⊢@{iProp Base GF} False :=
  oforest_assigned_done_false hk

end LantanaTest.Model.Ghost.OForest

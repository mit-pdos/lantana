/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources

/-! # Tests of the bytes an era has emitted

A monotone list: the half other than the state interpretation's splits into quarters that agree,
join and take an append together with it; two shares that add up to the whole take an append
together; a share gives a snapshot, which is a prefix of every later share.
See `Lantana/ToyMach/Resources.lean` and `docs/toymach.md`, §3.1. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.ToyMach

section Out

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ToyIn B]

variable {γs : EraNames}

/-! ## Shares -/

/-- The half of the era's bytes other than the state interpretation's, in two quarters: they agree
and join, and with the state interpretation's half an append updates the three. -/
example (bs₁ bs₂ bs₃ l : List Nat) :
    outVar γs bs₁ ⊢@{iProp B GF} outQuarter γs bs₂ -∗
      outQuarter γs bs₃ ==∗ ⌜bs₁ = bs₂ ∧ bs₂ = bs₃⌝ ∗ outVar γs (bs₁ ++ l) ∗
        outQuarter γs (bs₁ ++ l) ∗ outQuarter γs (bs₁ ++ l) := by
  iintro Hb H₂ H₃
  ihave %h₂₃ := outShare_agree _ _ _ _ _ $$ H₂ H₃
  subst h₂₃
  ihave H := (outVar_quarters γs bs₂).2 $$ [H₂ H₃]
  · iframe H₂ H₃
  imod outVar_update _ _ _ l $$ Hb H with ⟨%h₁₂, Hb, H⟩
  subst h₁₂
  icases (outVar_quarters γs (bs₁ ++ l)).1 $$ H with ⟨H₂, H₃⟩
  imodintro
  iframe Hb H₂ H₃
  ipureintro
  exact ⟨rfl, rfl⟩

/-- Two shares that add up to the whole take an append together. -/
example (bs₁ bs₂ l : List Nat) :
    outShare γs Qp.quarter bs₁ ⊢@{iProp B GF} outShare γs Qp.threeQuarters bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outShare γs Qp.quarter (bs₁ ++ l) ∗
        outShare γs Qp.threeQuarters (bs₁ ++ l) := by
  iintro H₁ H₂
  iapply outShare_update γs Qp.quarter_add_threeQuarters $$ H₁ H₂

/-! ## Snapshots -/

/-- A snapshot taken from a half, before an append, is a prefix of the half after it. -/
example (bs bs' l : List Nat) :
    outVar γs bs ⊢@{iProp B GF} outVar γs bs' ==∗
      outVar γs (bs ++ l) ∗ ⌜bs <+: bs ++ l⌝ := by
  iintro H₁ H₂
  ihave #Hs := outVar_snap $$ H₁
  imod outVar_update _ _ _ l $$ H₁ H₂ with ⟨-, H₁, -⟩
  ihave %h := outVar_snap_prefix _ _ _ $$ H₁ Hs
  imodintro
  iframe H₁
  ipureintro
  exact h

/-- The shares and the snapshots of the bytes live in the base. -/
example (q : Qp) (bs : List Nat) :
    HasRank (iprop(outShare γs q bs ∗ outVar γs bs ∗ outQuarter γs bs ∗ outSnap γs bs) :
      iProp B GF) Rank.zero :=
  inferInstance

end Out

end LantanaTest.ToyMach

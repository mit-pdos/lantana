/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.System.EraRegistry

/-! # Tests of the bytes an era has emitted

A monotone list: the half other than the state interpretation's splits into quarters that agree,
join and take an append together with it; two shares that add up to the whole take an append
together; a share gives a snapshot, which is a prefix of every later share. At a signature, a
snapshot taken after a pop is a prefix of the device's half after the next pop, and guarantees
with the era's names that while the era is live its bytes begin with the snapshot, or that the
era is over.
See `Lantana/ToyMach/Resources.lean` and `docs/toymach.md`, §3.1. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.ToyMach
open scoped Lantana.TrProp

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

section OutAt

variable {S : Sig} {G : S.Know} {γs : EraNames} {g : Nat}

/-! ## A snapshot after a pop -/

/-- Two pops, the first of the byte `b`: a snapshot taken after the first from the device's half
is a prefix of the device's half after the second, and guarantees the era's bytes. -/
example {b : Nat} {q bs : List Nat} {es : List Event} :
    eraName g γs ⊢@{S.iProp} queueVar γs (b :: q) -∗ outVar γs bs -∗ eventsVar es -∗
      (∀ R : S.iProp, S.guarAt G 0 R (TrProp.stateEvents fun σ es _ =>
          (σ.Live g ∧ bs ++ [b] <+: openBytes es) ∨ g < σ.gen) -∗ R -∗
        (queueVar γs q -∗ outVar γs (bs ++ [b]) -∗ eventsVar (es ++ [.byteOut b]) -∗
          S.wpDev G γs g .top) ∧
        (∀ bs', ⌜bs ++ [b] <+: bs'⌝ -∗ queueVar γs q.tail -∗ outVar γs bs' -∗
          eventsVar (es ++ [.byteOut b] ++ popEvents q) -∗ S.wpDev G γs g .top)) -∗
      S.wpDev G γs g .pop := by
  iintro #Hn Hq Hb He K
  iapply wpDev_pop $$ Hq Hb He
  iintro %_ Hq Hb He
  simp only [List.tail_cons, List.take_succ_cons, List.take_zero]
  rw [show popEvents (b :: q) = [.byteOut b] from rfl]
  ihave #Hs := outVar_snap $$ Hb
  ispecialize K $$ %iprop(eraName g γs ∗ outSnap γs (bs ++ [b])) [] [Hn Hs]
  · iapply guar_outSnap
  · iframe Hn Hs
  iapply wpDev_top
  iintro %d %hd
  rcases hd with rfl | rfl
  · icases K with ⟨K, -⟩
    iapply K $$ Hq Hb He
  · icases K with ⟨-, K⟩
    iapply wpDev_pop $$ Hq Hb He
    iintro %_ Hq Hb He
    ihave %h := outVar_snap_prefix _ _ _ $$ Hb Hs
    iapply K $$ %_ %h Hq Hb He

/-! ## The guarantee -/

/-- A snapshot of an era's bytes, with its names, guarantees that while the era is live its bytes
begin with the snapshot, or that the era is over. -/
example (bs : List Nat) :
    ⊢ S.guarAt G 0 iprop(eraName g γs ∗ outSnap γs bs)
      (TrProp.stateEvents fun σ es _ => (σ.Live g ∧ bs <+: openBytes es) ∨ g < σ.gen) :=
  guar_outSnap g γs bs

end OutAt

end LantanaTest.ToyMach

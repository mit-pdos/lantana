/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.RulesAt
public import Lantana.ToyMach.EraRegistry
public import Lantana.ToyMach.Ranks.EraRegistry
public import Lantana.ToyMach.Ranks.AtWorld

/-! Tests for the bytes an era has emitted as a monotone list: the half other than the state
interpretation's splits into quarters for an invariant and a third holder, which agree, join and,
with the state interpretation's half, take an append together; a snapshot taken after a pop from
the device's half is a prefix of the device's half after the next pop, and guarantees with the
era's names that while the era is live its bytes begin with the snapshot, or that the era is
over; the guarantee; and the axioms. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open NoStepIndex (HasRank)
open scoped Lantana.TrProp

section Out

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]

variable {γs : EraNames} {g : Nat}

/-! ## Shares -/

/-- The half of the era's bytes other than the state interpretation's, in two quarters for an
invariant and a third holder: the quarters agree and join, and with the state interpretation's
half an append updates the three. -/
example (bs₁ bs₂ bs₃ l : List Nat) :
    outVar γs bs₁ ⊢@{IProp GF} outShare γs (1 : Qp).half.half bs₂ -∗
      outShare γs (1 : Qp).half.half bs₃ ==∗ ⌜bs₁ = bs₂ ∧ bs₂ = bs₃⌝ ∗ outVar γs (bs₁ ++ l) ∗
        outShare γs (1 : Qp).half.half (bs₁ ++ l) ∗ outShare γs (1 : Qp).half.half (bs₁ ++ l) := by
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
    outShare γs Qp.quarter bs₁ ⊢@{IProp GF} outShare γs Qp.threeQuarters bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outShare γs Qp.quarter (bs₁ ++ l) ∗
        outShare γs Qp.threeQuarters (bs₁ ++ l) := by
  iintro H₁ H₂
  iapply outShare_update γs Qp.quarter_add_threeQuarters $$ H₁ H₂

/-! ## A snapshot after a pop -/

/-- Two pops, the first of the byte `b`: a snapshot of the era's bytes taken after the first from
the device's half is a prefix of the device's half after the second; with the era's names, it
guarantees that while the era is live its bytes begin with the snapshot, or that the era is
over. -/
example {b : Nat} {q bs : List Nat} {es : List Event} :
    eraName g γs ⊢@{IProp GF} queueVar γs (b :: q) -∗ outVar γs bs -∗ eventsVar es -∗
      (∀ (s : GF.I) (R : IPropAt GF s), (R.1 ⊨ₜ TrProp.stateEvents fun σ es _ =>
          (σ.Live g ∧ bs ++ [b] <+: openBytes es) ∨ g < σ.gen) -∗ R.1 -∗
        (queueVar γs q -∗ outVar γs (bs ++ [b]) -∗ eventsVar (es ++ [.byteOut b]) -∗
          wpDev γs g .top) ∧
        (∀ bs', ⌜bs ++ [b] <+: bs'⌝ -∗ queueVar γs q.tail -∗ outVar γs bs' -∗
          eventsVar (es ++ [.byteOut b] ++ popEvents q) -∗ wpDev γs g .top)) -∗
      wpDev γs g .pop := by
  iintro #Hn Hq Hb He K
  iapply wpDev_pop $$ Hq Hb He
  iintro %_ Hq Hb He
  simp only [List.tail_cons, List.take_succ_cons, List.take_zero]
  rw [show popEvents (b :: q) = [.byteOut b] from rfl]
  ihave #Hs := outVar_snap $$ Hb
  ispecialize K $$ %_ %⟨iprop(eraName g γs ∗ outSnap γs (bs ++ [b])), HasRank.fits⟩ [] [Hn Hs]
  · iapply guar_outSnap
  · dsimp only
    iframe Hn Hs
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
    ⊢@{IProp GF} iprop(eraName g γs ∗ outSnap γs bs) ⊨ₜ
      TrProp.stateEvents fun σ es _ => (σ.Live g ∧ bs <+: openBytes es) ∨ g < σ.gen :=
  guar_outSnap g γs bs

end Out

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.guar_outSnap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_outSnap

/--
info: 'Lantana.ToyMach.outShare_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms outShare_update

/--
info: 'Lantana.ToyMach.outVar_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms outVar_update

/--
info: 'Lantana.ToyMach.outShare_snap_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms outShare_snap_prefix

/--
info: 'Lantana.ToyMach.eraMirror_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eraMirror_alloc

/--
info: 'Lantana.ToyMach.wpDev_pop_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDev_pop_acc

/--
info: 'Lantana.ToyMach.wpDevAt_pop_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_pop_acc

end LantanaTest.ToyMach

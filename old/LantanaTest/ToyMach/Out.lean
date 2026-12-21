/- Waits for the toy's rules and its registry of an era: `wpDev`, `wpDev_pop`, `wpDev_top`
(`old/Lantana/ToyMach/Rules.lean`) and `guar_outSnap`
(`old/Lantana/ToyMach/System/EraRegistry.lean`). The tests of the shares of the bytes, which
need only the resources, are `LantanaTest/ToyMach/Out.lean`. -/
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.System.EraRegistry

/-! # Tests of the bytes an era has emitted: a snapshot after a pop and its guarantee

A snapshot taken after a pop is a prefix of the device's half after the next pop, and guarantees
with the era's names that while the era is live its bytes begin with the snapshot, or that the
era is over.
See `docs/toymach.md`, §3.1. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open NoStepIndex (HasRank)
open scoped Lantana.TrProp

section Out

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]

variable {γs : EraNames} {g : Nat}

/-! ## A snapshot after a pop -/

/-- Two pops, the first of the byte `b`: a snapshot taken after the first from the device's half
is a prefix of the device's half after the second, and guarantees the era's bytes. -/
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

end LantanaTest.ToyMach

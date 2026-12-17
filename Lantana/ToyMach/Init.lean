/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas
public import Lantana.ToyMach.Spec

/-! # ToyMach: the initial resources

The events parse as eras (`eras_of_eraBytes`); the allocation of the toy's ghost state
(`toyGS_alloc`) and the state interpretation at the initial configuration
(`stateInterp_init`), the resources from which adequacy starts the power thread.  The closed
world and adequacy are in `Lantana.ToyMach.System.World`.
See `docs/toymach.md`, §4. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana.Model
open scoped Lantana.TrProp

/-! ## The events -/

/-- Well-formed events parse as eras, the last one open exactly when the bytes of an open era are
given. -/
theorem eras_of_eraBytes {es : List Event} {g : Nat} {o : Option (List Nat)}
    (h : EraBytes es g o) : Eras es g o.isSome := by
  induction h with
  | nil => exact .nil
  | powerOn _ ih => exact .powerOn ih
  | byteOut b _ _ ih => exact .byteOut b ih
  | powerOff _ ih => exact .powerOff ih

/-! ## Allocating the toy's ghost state -/

section Alloc

variable {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] [ToyGpreS_gen GS]

/-- The toy's ghost state from its global names. -/
abbrev ToyGS_gen.ofNames (γp γg γe γn γb γh : GName) : ToyGS_gen GS where
  toToyGpreS := inferInstance
  powerName := γp
  genName := γg
  eventsName := γe
  erasName := γn
  billsName := γb
  haltedName := γh

/-- The toy's global ghost state, from nothing: both halves of the power mirror at generation `0`
with the power off, the generation at `0`, both halves of the events at `[]`, no era names, no
records of bills and no records of halted harts. -/
theorem toyGS_alloc :
    ⊢@{PROP} |==> ∃ _ : ToyGS_gen GS, powerVar 0 false ∗ powerVar 0 false ∗ genAuth 0 ∗
      eventsVar [] ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth [] := by
  letI : MonoNatG_gen GS := ⟨ToyGpreS_gen.genG, 0⟩
  imod ghost_var_alloc_halves (PROP := PROP) ((0, false) : Nat × Bool) with ⟨%γp, Hp, Hp'⟩
  imod ghost_var_alloc_halves (PROP := PROP) ([] : List Event) with ⟨%γe, He, He'⟩
  imod MonoList.own_alloc (G := GS) ([] : List EraNames) with ⟨%γn, Hn, -⟩
  imod MonoNat.own_alloc (G := GS) ⟨0⟩ with ⟨%γg, Hg, -⟩
  imod ghost_map_alloc_empty (G := GS) (K := ThreadId) (V := BillRecord) (H := ThreadMap)
    with ⟨%γb, Hb⟩
  imod MonoList.own_alloc (G := GS) ([] : List (ThreadId × Nat × HartId)) with ⟨%γh, Hh, -⟩
  imodintro
  letI : ToyGS_gen GS := ToyGS_gen.ofNames γp γg γe γn γb γh
  iexists inferInstance
  have hg : MonoNat.auth_own (G := GS) (PROP := PROP) γg (.own 1) ⟨0⟩ =
    genAuth (PROP := PROP) 0 := rfl
  rw [← hg]
  unfold powerVar eventsVar erasAuth billsAuth haltedAuth
  iframe Hp Hp' Hg He He' Hn Hb Hh

end Alloc

/-! ## The start -/

section Start

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS] [ToyGS_gen GS]

/-- The pure facts of the state interpretation hold at the initial configuration. -/
theorem StateOk.init : StateOk initState [] initPool :=
  ⟨Shape.init MState.reset, MState.viewOk_reset, .nil⟩

open Iris.Std in
/-- The state interpretation at the initial configuration, from the halves of the mirrors that
it holds, no era names, no records, the power thread's empty bill and the counts of all
assumptions. -/
theorem stateInterp_init :
    powerVar 0 false ∗ genAuth 0 ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth [] ∗
      thCarriers 0 ∅ ∗ Fair.counts (fun _ : Idx => some 0) ⊢@{PROP}
      |==> stateInterp initState [] initPool := by
  rw [stateInterp_eq]
  iintro ⟨Hp, Hg, He, Hn, Ha, Hh, HB, Hc⟩
  imod billIs_alloc ∅ 0 ∅ (get?_empty 0) $$ Ha with ⟨Ha, Hb, Hb'⟩
  imodintro
  isplitr
  · ipureintro
    exact StateOk.init
  isplitl [Hp Hg He Hn]
  · unfold stateMirrors initState
    iframe Hp Hg He
    iexists []
    iframe Hn
    isplitr
    · ipureintro
      rfl
    · rw [curMirror_of_pow_eq_false rfl]
      iempintro
  isplitr [Hh]
  · unfold ledger
    rw [show initPool = [Expr.power] from rfl, List.length_singleton]
    icases (Fair.countsOn_true (PROP := PROP) (fun _ : Idx => 0)).2 $$ Hc with Hc
    icases (Fair.countsOn_union (PROP := PROP) (S := fun _ => True)
      (S₁ := fun f : Idx => f.owner = 0)
      (S₂ := fun f : Idx => 1 ≤ f.owner) (fun _ => 0)
      (fun f => show True ↔ f.owner = 0 ∨ 1 ≤ f.owner from
        ⟨fun _ => Nat.eq_zero_or_pos _, fun _ => trivial⟩)
      (fun f (h₁ : f.owner = 0) (h₂ : 1 ≤ f.owner) => by
        rw [h₁] at h₂
        exact Nat.not_succ_le_zero 0 h₂)).1 $$ Hc with ⟨-, Hc⟩
    iframe Hc
    isplitl [Ha]
    · iexists _
      iframe Ha
      ipureintro
      intro j hj
      rw [get?_insert_ne (show 0 ≠ j by omega), get?_empty]
    iapply BigSepL.bigSepL_singleton.mpr
    iexists ∅
    rw [ledgerEntry_power]
    iframe Hb HB Hb'
  · unfold haltedMirror
    iexists []
    iframe Hh
    ipureintro
    exact nofun

end Start

end Lantana.ToyMach

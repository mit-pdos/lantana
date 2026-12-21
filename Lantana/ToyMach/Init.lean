/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Ledger
public import Lantana.ToyMach.Spec

/-! # ToyMach: the initial resources

The initial element of the toy's ghost state and the state interpretation at the initial
configuration: the resources from which adequacy starts the power thread. The toy's ghost state
is fixed in the base, so its initial element replaces allocation: it holds the whole of the
generation and the power bit, of the events, and the whole authority of the generation, of the
names of the eras and of the records of the bills and of the halted harts (`toyInit`); its
ownership gives them (`ownBaseIn_toyInit`). See `docs/toymach.md`, §4.

## Main statements
`toyInit`, `toyInit_valid`, `ownBaseIn_toyInit`, `exists_toy_init`, `stateInterp_init` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std ORA NoStepIndex

universe v

/-! ## The initial element of the toy's ghost state -/

section Init

/-- The initial element of the toy's ghost state: the whole of the generation `0` with the power
off and of the events `[]`, the whole authority of the generation `0`, of the names of the eras
`[]`, of the records of the bills, empty, and of the records of the halted harts `[]`; the maps of
names of the eras' mirrors are empty. -/
def toyInit : ToyR :=
  (some (DFracAgree.mk (.own 1) ⟨((0, false) : Nat × Bool)⟩),
    MonoNat.auth (.own 1) (MaxNat.ofNat 0),
    some (DFracAgree.mk (.own 1) ⟨([] : List Event)⟩),
    MonoList.auth (.own 1) (([] : List EraNames).map DiscreteO.mk),
    ghostMapInit ThreadId ThreadMap,
    MonoList.auth (.own 1) (([] : List (ThreadId × Nat × HartId)).map DiscreteO.mk),
    UCMRA.unit, UCMRA.unit, UCMRA.unit)

/-- The initial element is valid: every authority is whole and alone. -/
theorem toyInit_valid : ✓ toyInit :=
  ⟨ghostVarAt_init_valid _, MonoNat.auth_valid _, ghostVarAt_init_valid _,
    monoListAt_init_valid _, ghostMapAt_init_valid, monoListAt_init_valid _,
    UCMRA.unit_valid, UCMRA.unit_valid, UCMRA.unit_valid⟩

/-- Ownership of an element of the toy's ghost state is ownership of its cells. -/
theorem ownOf_toyR {M : Type v} [UCMRA M] {c : Component ToyR M}
    (p : Option (GhostVarR (Nat × Bool))) (g : MonoNat) (e : Option (GhostVarR (List Event)))
    (n : MonoList (DiscreteO EraNames)) (b : GhostMapR ThreadId OblIds ThreadMap)
    (h : MonoList (DiscreteO (ThreadId × Nat × HartId))) (l : GenMap (MonoList (DiscreteO Nat)))
    (r : GenMap (GhostVarR (Option HartId))) (q : GenMap (GhostVarR (List Nat))) :
    ownOf c ((p, g, e, n, b, h, l, r, q) : ToyR) ⊣⊢
      ownOf (c.comp ToyR.power) p ∗ ownOf (c.comp ToyR.gen) g ∗ ownOf (c.comp ToyR.events) e ∗
        ownOf (c.comp ToyR.eras) n ∗ ownOf (c.comp ToyR.bills) b ∗
        ownOf (c.comp ToyR.halted) h ∗ ownOf (c.comp ToyR.eraLists) l ∗
        ownOf (c.comp ToyR.eraResv) r ∗ ownOf (c.comp ToyR.eraQueue) q :=
  (ownOf_pair (A₁ := Option (GhostVarR (Nat × Bool)))
    (A₂ := MonoNat × Option (GhostVarR (List Event)) × MonoList (DiscreteO EraNames) ×
      GhostMapR ThreadId OblIds ThreadMap × MonoList (DiscreteO (ThreadId × Nat × HartId)) ×
      GenMap (MonoList (DiscreteO Nat)) × GenMap (GhostVarR (Option HartId)) ×
      GenMap (GhostVarR (List Nat)))
    (c := c) p (g, e, n, b, h, l, r, q)).trans <| sep_congr .rfl <|
  (ownOf_pair _ _).trans <| sep_congr .rfl <|
  (ownOf_pair _ _).trans <| sep_congr .rfl <|
  (ownOf_pair _ _).trans <| sep_congr .rfl <|
  (ownOf_pair _ _).trans <| sep_congr .rfl <|
  (ownOf_pair _ _).trans <| sep_congr .rfl <|
  (ownOf_pair _ _).trans <| sep_congr .rfl <|
  ownOf_pair _ _

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ToyIn B]

/-- The initial element gives the two halves of the generation and the power bit and of the
events, the whole authority of the generation, of the names of the eras, of the records of the
bills and of the halted harts. -/
theorem ownBaseIn_toyInit :
    (ownBaseIn toyInit : iProp B GF) ⊢ powerVar 0 false ∗ powerVar 0 false ∗ genAuth 0 ∗
      eventsVar [] ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth [] := by
  have hs : (ownBaseIn toyInit : iProp B GF) ⊢
      ghostVarAt ToyIn.power (.own 1) ((0, false) : Nat × Bool) ∗ genAuth 0 ∗
        ghostVarAt ToyIn.events (.own 1) ([] : List Event) ∗ erasAuth [] ∗ billsAuth ∅ ∗
        haltedAuth [] ∗ emp :=
    (ownOf_toyR _ _ _ _ _ _ _ _ _).1.trans <| sep_mono_right <| sep_mono_right <|
      sep_mono_right <| sep_mono_right <| sep_mono_right <| sep_mono_right <|
      sep_elim_left.trans ownOf_unit.1
  iintro H
  icases hs $$ H with ⟨Hp, Hg, He, Hn, Hb, Hh, -⟩
  icases ghostVarAt_halves $$ Hp with ⟨Hp, Hp'⟩
  icases ghostVarAt_halves $$ He with ⟨He, He'⟩
  unfold powerVar eventsVar
  iframe Hp Hp' Hg He He' Hn Hb Hh

/-- The initial resources of the toy in a base: an element of the base, valid, whose ownership
gives the halves of the generation and the power bit and of the events, and the whole authority
of the generation, of the names of the eras and of the records (`ownBaseIn_toyInit`). A base
with the model and the trace layer composes `toyInit` with `modelInit` and `traceInit`. -/
theorem exists_toy_init :
    ∃ b : B, ✓ b ∧ ((ownBase b : iProp B GF) ⊢ powerVar 0 false ∗ powerVar 0 false ∗
      genAuth 0 ∗ eventsVar [] ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth []) :=
  ⟨ToyIn.toComponent.inj toyInit, Component.valid_inj_iff.2 toyInit_valid, ownBaseIn_toyInit⟩

end Init

/-! ## The start -/

section Start

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B]

/-- The pure facts of the state interpretation at the initial configuration. -/
theorem StateOk.init : StateOk initState [] initPool :=
  ⟨Shape.init MState.reset, MState.viewOk_reset, .nil⟩

/-- The state interpretation at the initial configuration, from the halves of the mirrors it
holds, the power thread's empty bill and the counts of all assumptions. -/
theorem stateInterp_init :
    powerVar 0 false ∗ genAuth 0 ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth [] ∗
      thCarriers 0 ∅ ∗ Fair.counts (fun _ : Idx => some 0) ⊢@{iProp B GF}
      |==> stateInterp initState [] initPool := by
  rw [stateInterp_eq]
  iintro ⟨Hp, Hg, He, Hn, Ha, Hh, HD, Hc⟩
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
    icases (Fair.countsOn_true (B := B) (GF := GF) (fun _ : Idx => 0)).2 $$ Hc with Hc
    icases (Fair.countsOn_union (B := B) (GF := GF) (S := fun _ => True)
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
    iframe Hb HD Hb'
  · unfold haltedMirror
    iexists []
    iframe Hh
    ipureintro
    exact nofun

end Start

end Lantana.ToyMach

end

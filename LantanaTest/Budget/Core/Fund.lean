/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Fund

/-! # Tests of units and funds

At any base with the model: a unit pays a step and a call of a lower depth, and a fork; fuel of a
new obligation, alone or as the seed of two, becomes a fund at a lower layer; the waits for an
obligation and for a fairness witness; a new obligation whose creation is paid at its own layer,
under any bound at any decoder; funds, units, paid costs and seeds have the rank zero, so an
invariant holds them; the proof mode takes one form of a fund for another, the fuel of one
obligation `k` for a form of the fund of the bill `{k}` and back.
See `Lantana/Budget/Core/Fund.lean` and `docs/budget.md`, §5. -/

namespace LantanaTest.Budget.Fund

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Budget
open Ordinals (Ordinal)
open scoped Lantana.Measure

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [Model.ModelIn Idx B] {D : OblIds} {L : Layer}

/-! ## Units -/

/-- A unit pays a step and a call of a lower depth. -/
example (d' d : Depth) (h : d' < d) :
    unit D L d ⊢@{iProp B GF} |==> (Obl.fuels D 1 ∗ unit D L d') := by
  iintro H
  imod pay (.seq (.steps 1) (.call d')) ⟨trivial, h⟩ $$ H with H
  icases (paid_seq _ _).1 $$ H with ⟨H₁, H₂⟩
  imodintro
  isplitl [H₁]
  · iapply paid_steps 1 $$ H₁
  · iapply (paid_call d').1 $$ H₂

/-- A fork of a thread with a part `K` of the bill, by a function that calls a function of the
depth `d`: the unit pays the fork's step, the first step of the new thread and a unit of the
depth `d` for it. -/
example (K : OblIds) (h : K ⊆ D) (d : Depth) :
    unit D L (Depth.above [d]) ⊢@{iProp B GF} |==> (Obl.fuels D 1 ∗ Obl.fuels K 1 ∗ unit K L d) :=
  unit_fork h (by depth_lt)

/-! ## Fuel of new obligations -/

/-- The unit of fuel of a new obligation at the layer `2` is a fund of any measure at the layer
`1`. -/
example (k : OblId) : Obl.fuel k 2 1 ⊢@{iProp B GF} |==> fund {k} 1 ℵ :=
  fund_adopt (by layer_lt) k ℵ

/-- The fuel of two new obligations is their seed, a fund of any measure at a lower layer. -/
example (k₁ k₂ : OblId) (h : k₁ ≠ k₂) (ℓ : Layer) (hL : L < ℓ) (μ : Measure) :
    Obl.fuel k₁ ℓ 1 ∗ Obl.fuel k₂ ℓ 1 ⊢@{iProp B GF} |==> fund {k₁, k₂} L μ := by
  iintro H
  ihave H := (seed_pair h ℓ).2 $$ H
  iapply seed_fund hL μ $$ H

/-! ## Waits -/

/-- A wait for an obligation `k` below the funds: each pass has one unit of fuel of each
obligation of the bill, and a credit of `k` starts the next pass. -/
example (k : OblId) {ℓ : Layer} (h : ℓ < L) (Q : iProp B GF) :
    fund D L (1 * ▽ + 1) ⊢ Wit.layer k ℓ -∗
      □ ((Wit.cred k 1 ==∗ Q) -∗ Obl.fuels D 1 -∗ Q) -∗ |==> Q := by
  iintro HF #Hl #Hpass
  iapply fund_wait_ind k h 1 Q $$ HF Hl
  imodintro
  iintro Hnext
  imodintro
  iintro HF
  iapply Hpass $$ Hnext
  iapply fund_fuels 1 $$ HF

/-- A wait for a grant of the fairness witness `kw`: each pass has one unit of fuel of each
obligation of the bill, and a credit of `kw` starts the next pass. -/
example (kw : FairWitId) (f : Idx) (e : Nat) (Q : iProp B GF) :
    fund D L (1 * ▽ + 1) ⊢ Fair.wit kw f e -∗
      □ ((Fair.cred kw 1 ==∗ Q) -∗ Obl.fuels D 1 -∗ Q) -∗ |==> Q := by
  iintro HF Hw #Hpass
  icases Fair.fuels_init kw f e $$ Hw with ⟨%α, Hα⟩
  iapply fund_fair_ind kw α 1 Q $$ HF Hα
  imodintro
  iintro Hnext
  imodintro
  iintro HF
  iapply Hpass $$ Hnext
  iapply fund_fuels 1 $$ HF

/-! ## New obligations -/

section New

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}
variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Iris.ProgramLogic.Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- A thread creates an obligation of the layer `2` and pays at its creation a unit of the
depth `δ` at the obligation's own layer; the obligation's unit of fuel is a fund at the layer
`1`. -/
example (E : NSet Name) (i : ThreadId) (K : OblIds) (δ : Depth) :
    thKids i K ∗ thCarriers i D ⊢@{iProp B GF}
      mupd β d E E iprop(∃ k : OblId, thKids i (K.insert k) ∗ thCarriers i (D.insert k) ∗
        unit {k} 2 δ ∗ fund {k} 1 ℵ) := by
  iintro ⟨Hk, HD⟩
  ihave Hl := Par.le_thread (B := B) (GF := GF) i 2
  imod new_paid E (.thread i) K D 2 (.call δ) $$ Hl Hk HD with ⟨%k, %-, Hk, HD, -, -, F, P, -⟩
  imod fund_adopt (L := 1) (by layer_lt) k ℵ $$ F with F
  imodintro
  iexists k
  iframe Hk HD F
  iapply (paid_call δ).1 $$ P

end New

/-! ## Ranks -/

/-- Funds, units, paid costs and seeds have the rank zero, found by instance search. -/
example (μ : Measure) (d : Depth) (κ : Cost) :
    HasRank (iprop(fund D L μ ∗ unit D L d ∗ paid D L κ ∗ seed D L) : iProp B GF) Rank.zero :=
  inferInstance

/-! ## The forms of a fund in the proof mode -/

/-- A paid call frames the unit of its depth, and the unit is taken for the paid call. -/
example (P : iProp B GF) (d : Depth) :
    paid D L (.call d) ∗ P ⊢@{iProp B GF} unit D L d ∗ P := by
  iintro ⟨HB, HP⟩
  iframe HB HP

example (d : Depth) : unit D L d ⊢@{iProp B GF} paid D L (.call d) := by
  iintro HB
  iexact HB

/-- The fuel of each obligation of the bill meets a law of seeds, and a seed passes for it. -/
example (ℓ : Layer) (h : L < ℓ) (d : Depth) :
    ([∗set] k ∈ D, Obl.fuel k ℓ 1) ⊢@{iProp B GF} |==> unit D L d := by
  iintro HF
  iapply seed_unit h d $$ HF

example (ℓ : Layer) : seed D ℓ ⊢@{iProp B GF} [∗set] k ∈ D, Obl.fuel k ℓ 1 := by
  iintro HF
  iexact HF

/-- Units, paid steps and funds pass for the fuel of the bill and for one another. -/
example (d : Depth) (μ : Measure) :
    ([∗set] k ∈ D, Obl.fuel k L d.unit) ∗ paid D L (.steps 1) ∗ fund D L μ ⊢@{iProp B GF}
      unit D L d ∗ seed D L ∗ [∗set] k ∈ D, Obl.fuel k L μ := by
  iintro ⟨HU, HS, HF⟩
  iframe HU HS HF

/-- A law of units takes a paid call. -/
example (d : Depth) : paid D L (.call d) ⊢@{iProp B GF} |==> seed D L := by
  iintro HB
  iapply unit_seed d $$ HB

/- Two forms of different funds are not taken for each other. -/
/-- error: iexact: cannot unify paid D L (Cost.call d) and unit D L d' -/
#guard_msgs in
example (d d' : Depth) : paid D L (.call d) ⊢@{iProp B GF} unit D L d' := by
  iintro HB
  iexact HB

/-- The fuel of one obligation `k` passes for a unit, a seed and a law's fund of the bill `{k}`. -/
example (k : OblId) (d : Depth) : Obl.fuel k L d.unit ⊢@{iProp B GF} unit {k} L d := by
  iintro HF
  iexact HF

example (k : OblId) (ℓ : Layer) (P : iProp B GF) :
    Obl.fuel k ℓ 1 ∗ P ⊢@{iProp B GF} seed {k} ℓ ∗ P := by
  iintro ⟨HF, HP⟩
  iframe HF HP

/-- A law takes the fuel of `k` once it is given the bill: the proof mode's synthesis does not try
an instance that fixes an argument still unknown, and `fuel_isFund` fixes the bill to `{k}`. -/
example (k : OblId) (ℓ : Layer) (h : L < ℓ) (d : Depth) :
    Obl.fuel k ℓ 1 ⊢@{iProp B GF} |==> unit {k} L d := by
  iintro HF
  iapply seed_unit (D := {k}) h d $$ HF

/-- A unit, paid steps and a seed of the bill `{k}` pass for the fuel of `k`. -/
example (k : OblId) (d : Depth) : unit {k} L d ⊢@{iProp B GF} Obl.fuel k L d.unit := by
  iintro HB
  iexact HB

example (k : OblId) (n : Nat) (P : iProp B GF) :
    paid {k} L (.steps n) ∗ P ⊢@{iProp B GF} Obl.fuel k L n ∗ P := by
  iintro ⟨HB, HP⟩
  iframe HB HP

example (k : OblId) (ℓ : Layer) (h : L < ℓ) (μ : Measure) :
    seed {k} ℓ ⊢@{iProp B GF} |==> fund {k} L μ := by
  iintro HS
  iapply fund_adopt h k μ $$ HS

/- The fuel of one obligation is not a fund of another obligation's bill. -/
/-- error: iexact: cannot unify Obl.fuel k L d.unit and unit {k'} L d -/
#guard_msgs in
example (k k' : OblId) (d : Depth) : Obl.fuel k L d.unit ⊢@{iProp B GF} unit {k'} L d := by
  iintro HF
  iexact HF

/-- So an invariant holds them, under any bound that has the rank zero. -/
example {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U] {β : Bound Ordinal.{2}}
    [RankIn Rank.zero β] {Dc : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF}
    [ReadsNative Dc] (E N : NSet Name) [InfiniteNames N] (d : Depth) (κ : Cost) :
    unit D L d ∗ paid D L κ ⊢@{iProp B GF}
      fupd β (dec Dc) E E (invP N iprop(unit D L d ∗ paid D L κ)) :=
  invP_alloc N

end LantanaTest.Budget.Fund

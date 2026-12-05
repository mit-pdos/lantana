/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Fund

/-! # Gas and clocks

`Budget.gas G w d μ` holds a unit of the depth `d` for each step of code of a size below `μ`; a
step or a call takes one unit when the code that is left is smaller.  `Budget.clock` pays one
pass of a loop for each step down a well-founded rank.  `Budget.enter`, `Budget.enter_wait` and
`Budget.enter_loop` start a function that calls functions of the depths of a list.
See `docs/budget.md`, §6. -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- A unit of the depth `d` for each step of code of a size below `μ`. -/
def gas (G : OblIds) (w : WaitLevel) (d : Depth) (μ : Measure) : IProp GF :=
  fund G w (d.unit * μ)

/-- A clock at the rank `a`: the cost `κ` of one pass for each step down. -/
def clock (G : OblIds) (w : WaitLevel) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) : IProp GF :=
  fund G w (κ.measure * ⟪hwf, a⟫)

variable {G : OblIds} {w : WaitLevel}

/-! ## Gas -/

theorem paid_gas (d : Depth) : paid (GF := GF) G w (.gas d) ⊣⊢ gas G w d ℵ := .rfl

/-- A unit starts the gas of code of any size, at any lower depth. -/
theorem unit_gas {d D : Depth} (h : d < D) : unit (GF := GF) G w D ⊢ |==> gas G w d ℵ :=
  pay (.gas d) (Cost.below_gas h)

/-- The gas gives one unit and stays the gas of any smaller size. -/
theorem gas_take {d : Depth} {μ' μ : Measure} (h : μ' < μ) :
    gas (GF := GF) G w d μ ⊢ |==> (gas G w d μ' ∗ unit G w d) :=
  fund_mul d.unit h

/-- The gas pays one step and stays the gas of any smaller size. -/
theorem gas_step {d : Depth} {μ' μ : Measure} (h : μ' < μ) :
    gas (GF := GF) G w d μ ⊢ |==> (gas G w d μ' ∗ Obl.fuels G ((1 : Nat) : Measure)) := by
  iintro H
  imod gas_take h $$ H with ⟨H, HU⟩
  imod unit_fuels d $$ HU with HF
  imodintro
  iframe

/-- The gas pays one call of a depth and a wait level at or below its own, and stays the gas of
any smaller size. -/
theorem gas_call {w' : WaitLevel} {d' d : Depth} {μ' μ : Measure} (h : μ' < μ) (hw : w' ≤ w)
    (hd : d' ≤ d) :
    gas (GF := GF) G w d μ ⊢ |==> (gas G w d μ' ∗ unit G w' d') := by
  iintro H
  imod gas_take h $$ H with ⟨H, HU⟩
  imod unit_mono hw hd $$ HU with HU
  imodintro
  iframe

/-- The gas of a wait level is gas of the levels below. -/
theorem gas_waitLevel_mono {w' : WaitLevel} (h : w' ≤ w) (d : Depth) (μ : Measure) :
    gas (GF := GF) G w d μ ⊢ |==> gas G w' d μ :=
  fund_waitLevel_mono h _

theorem gas_subset {A B : OblIds} (d : Depth) (μ : Measure) (h : B ⊆ A) :
    gas (GF := GF) A w d μ ⊢ gas B w d μ :=
  fund_subset _ h

theorem gas_union (A B : OblIds) (d : Depth) (μ : Measure) :
    gas (GF := GF) A w d μ ⊢ gas B w d μ -∗ gas (A ∪ B) w d μ :=
  fund_union A B _

theorem gas_erase (k : OblId) (d : Depth) (μ : Measure) :
    gas (GF := GF) G w d μ ⊢ gas (G.erase k) w d μ :=
  fund_subset _ fun _ hx => (Std.ExtTreeSet.mem_erase.mp hx).2

theorem gas_diff (K : OblIds) (d : Depth) (μ : Measure) :
    gas (GF := GF) G w d μ ⊢ gas (G \ K) w d μ :=
  fund_subset _ LawfulSet.diff_subset_left

/-- One unit of fuel above the funds is the gas of its obligation. -/
theorem gas_adopt {ℓ : Layer} (h : w.fundLayer < ℓ) (k : OblId) (d : Depth) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ |==> gas {k} w d μ :=
  fund_adopt h k _

/-- The bill takes a new obligation, whose unit of fuel above the funds is its gas. -/
theorem gas_insert {ℓ : Layer} (h : w.fundLayer < ℓ) (k : OblId) (d : Depth) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ gas G w d μ ==∗ gas (G.insert k) w d μ := by
  iintro Hk H
  imod gas_adopt h k d μ $$ Hk with Hk
  imodintro
  rw [insert_eq_singleton_union_extTreeSet]
  iapply gas_union {k} G d μ $$ Hk H

/-- The bill takes a new obligation, whose unit of fuel above the funds is its gas and a unit of
any depth, for the thread that the obligation moves to. -/
theorem gas_insert_unit {ℓ : Layer} (h : w.fundLayer < ℓ) (k : OblId) (d : Depth) (μ : Measure)
    (d' : Depth) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ gas G w d μ ==∗ (gas (G.insert k) w d μ ∗ unit {k} w d') := by
  have hk : Obl.fuel (GF := GF) k ℓ 1 ⊢ |==> (gas {k} w d μ ∗ unit {k} w d') :=
    (fund_adopt h k (d.unit * μ + d'.unit)).trans (BIUpdate.mono (fund_add _ _).1)
  iintro Hk H
  imod hk $$ Hk with ⟨Hk, HU⟩
  imodintro
  iframe HU
  rw [insert_eq_singleton_union_extTreeSet]
  iapply gas_union {k} G d μ $$ Hk H

/-! ## Clocks -/

/-- A paid loop starts a clock at any rank and pays the first pass. -/
theorem paid_loop (κ : Cost) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) :
    paid (GF := GF) G w (.loop κ) ⊢ |==> (clock G w κ hwf a ∗ paid G w κ) :=
  fund_mul κ.measure (Measure.embed_lt_large hwf a)

/-- A step down the rank pays one pass. -/
theorem clock_tick (κ : Cost) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A}
    (h : r a' a) :
    clock (GF := GF) G w κ hwf a ⊢ |==> (clock G w κ hwf a' ∗ paid G w κ) :=
  fund_mul κ.measure (Measure.embed_lt_embed hwf h)

/-- A unit starts a clock at any rank, for passes whose calls are of lower depths, and pays the
first pass. -/
theorem unit_clock {D : Depth} (κ : Cost) (h : κ.Below D) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    unit (GF := GF) G w D ⊢ |==> (clock G w κ hwf a ∗ paid G w κ) :=
  (pay (.loop κ) h).trans ((BIUpdate.mono (paid_loop κ hwf a)).trans BIUpdate.trans)

/-! ## The entry of a function -/

/-- The entry of a function that calls functions of the depths `ds`: the gas of its body. -/
theorem enter {ds : List Depth} :
    unit (GF := GF) G w (Depth.above ds) ⊢ |==> gas G w (Depth.inner ds) ℵ :=
  unit_gas (Depth.inner_lt_above ds)

/-- The entry of a function that keeps the unit of one call apart from its gas: the gas may move
to a lower wait level, and the call stays at the function's own. -/
theorem enter_keep {ds : List Depth} {d : Depth} (h : d < Depth.above ds) :
    unit (GF := GF) G w (Depth.above ds) ⊢ |==> (unit G w d ∗ gas G w (Depth.inner ds) ℵ) :=
  (pay (.seq (.call d) (.gas (Depth.inner ds)))
    ⟨h, Cost.below_gas (Depth.inner_lt_above ds)⟩).trans (BIUpdate.mono (paid_seq _ _).1)

/-- The entry of a function that waits: each pass has the gas of the body. -/
theorem enter_wait {ds : List Depth} :
    unit (GF := GF) G w (Depth.above ds) ⊢ |==> paid G w (.wait (.gas (Depth.inner ds))) :=
  pay (.wait (.gas (Depth.inner ds))) (Cost.below_gas (Depth.inner_lt_above ds))

/-- The entry of a function that loops on a rank: each pass has the gas of the body. -/
theorem enter_loop {ds : List Depth} {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) :
    unit (GF := GF) G w (Depth.above ds) ⊢
      |==> (clock G w (.gas (Depth.inner ds)) hwf a ∗ gas G w (Depth.inner ds) ℵ) :=
  unit_clock (.gas (Depth.inner ds)) (Cost.below_gas (Depth.inner_lt_above ds)) hwf a

/-- A wait whose passes each have the gas of code of any size. -/
theorem gas_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < w.fundLayer) (Q : IProp GF) {d : Depth} :
    paid G w (.wait (.gas d)) ⊢ Wit.layer k ℓ -∗
      □ ((Wit.cred k 1 ==∗ Q) ==∗ gas G w d ℵ -∗ Q) -∗ |==> Q :=
  paid_wait_ind k h Q

/-- A wait for a grant of the fairness witness `kw`: each pass has the gas of the body. -/
theorem gas_fair_ind (kw : FairWitId) (α : Fuel) (Q : IProp GF) {d : Depth} :
    paid G w (.wait (.gas d)) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ gas G w d ℵ -∗ Q) -∗ |==> Q :=
  paid_fair_ind kw α Q

end Lantana.Budget

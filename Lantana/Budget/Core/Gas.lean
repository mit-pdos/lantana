/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Fund

/-! # Gas and clocks

`Budget.gas G L d μ` holds a unit of the depth `d` for each step of code of a size below `μ`; a
step or a call takes one unit when the code that is left is smaller.  `Budget.clock` pays one
pass of a loop for each step down a well-founded rank.  `Budget.enter`, `Budget.enter_keep`,
`Budget.enter_wait`, `Budget.enter_wait_gas` and `Budget.enter_loop` start a function that calls
functions of the depths of a list.
See `docs/budget.md`, §6. -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : WorldSig} {Idx : Type} [ModelGS Idx GF.G]

/-- A unit of the depth `d` for each step of code of a size below `μ`. -/
def gas (G : OblIds) (L : Layer) (d : Depth) (μ : Measure) : IProp GF :=
  fund G L (d.unit * μ)

instance gas_hasRank (G : OblIds) (L : Layer) (d : Depth) (μ : Measure) :
    HasRank (gas (GF := GF) G L d μ) Rank.zero := by
  unfold gas; infer_instance

/-- A clock at the rank `a`: the cost `κ` of one pass for each step down. -/
def clock (G : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) : IProp GF :=
  fund G L (κ.measure * ⟪hwf, a⟫)

instance clock_hasRank (G : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) : HasRank (clock (GF := GF) G L κ hwf a) Rank.zero := by
  unfold clock; infer_instance

variable {G : OblIds} {L : Layer}

/-! ## Gas -/

theorem paid_gas (d : Depth) : paid (GF := GF) G L (.gas d) ⊣⊢ gas G L d ℵ := .rfl

/-- A unit starts the gas of code of any size, at any lower depth. -/
theorem unit_gas {d D : Depth} (h : d < D) : unit (GF := GF) G L D ⊢ |==> gas G L d ℵ :=
  pay (.gas d) (Cost.gas_below h)

/-- The gas gives one unit and stays the gas of any smaller size. -/
theorem gas_take {d : Depth} {μ' μ : Measure} (h : μ' < μ) :
    gas (GF := GF) G L d μ ⊢ |==> (gas G L d μ' ∗ unit G L d) :=
  fund_mul d.unit h

/-- The gas pays any cost whose calls are of depths below its own, and stays the gas of any
smaller size. -/
theorem gas_pay {d : Depth} {μ' μ : Measure} (h : μ' < μ) (κ : Cost) (hκ : κ.Below d) :
    gas (GF := GF) G L d μ ⊢ |==> (gas G L d μ' ∗ paid G L κ) := by
  iintro H
  imod gas_take h $$ H with ⟨H, HU⟩
  imod pay κ hκ $$ HU with HP
  imodintro
  iframe

/-- The gas pays one step and stays the gas of any smaller size. -/
theorem gas_step {d : Depth} {μ' μ : Measure} (h : μ' < μ) :
    gas (GF := GF) G L d μ ⊢ |==> (gas G L d μ' ∗ Obl.fuels G ((1 : Nat) : Measure)) :=
  (gas_pay h (.steps 1) trivial).trans (BIUpdate.mono (sep_mono_right (paid_steps 1)))

/-- The gas pays one call of a depth and a layer at or below its own, and stays the gas of
any smaller size. -/
theorem gas_call {L' : Layer} {d' d : Depth} {μ' μ : Measure} (h : μ' < μ) (hL : L' ≤ L)
    (hd : d' ≤ d) :
    gas (GF := GF) G L d μ ⊢ |==> (gas G L d μ' ∗ unit G L' d') := by
  iintro H
  imod gas_take h $$ H with ⟨H, HU⟩
  imod unit_mono hL hd $$ HU with HU
  imodintro
  iframe

/-- The gas of a layer is gas of the layers below. -/
theorem gas_layer_mono {L' : Layer} (h : L' ≤ L) (d : Depth) (μ : Measure) :
    gas (GF := GF) G L d μ ⊢ |==> gas G L' d μ :=
  fund_layer_mono h _

theorem gas_subset {A B : OblIds} (d : Depth) (μ : Measure) (h : B ⊆ A) :
    gas (GF := GF) A L d μ ⊢ gas B L d μ :=
  fund_subset _ h

theorem gas_union (A B : OblIds) (d : Depth) (μ : Measure) :
    gas (GF := GF) A L d μ ⊢ gas B L d μ -∗ gas (A ∪ B) L d μ :=
  fund_union A B _

theorem gas_erase (k : OblId) (d : Depth) (μ : Measure) :
    gas (GF := GF) G L d μ ⊢ gas (G.erase k) L d μ :=
  fund_subset _ fun _ hx => (Std.ExtTreeSet.mem_erase.mp hx).2

theorem gas_diff (K : OblIds) (d : Depth) (μ : Measure) :
    gas (GF := GF) G L d μ ⊢ gas (G \ K) L d μ :=
  fund_subset _ LawfulSet.diff_subset_left

/-- One unit of fuel above the funds is the gas of its obligation. -/
theorem gas_adopt {ℓ : Layer} (h : L < ℓ) (k : OblId) (d : Depth) (μ : Measure) :
    Obl.fuel (PROP := IProp GF) k ℓ 1 ⊢ |==> gas {k} L d μ :=
  fund_adopt h k _

/-- The bill takes a new obligation, whose unit of fuel is its own gas at any layer below it, of
the depth and the size of the gas of the bill. -/
theorem gas_part {ℓ L' : Layer} (h : L' < ℓ) (k : OblId) {d : Depth} {μ : Measure} :
    Obl.fuel (PROP := IProp GF) k ℓ 1 ⊢ gas G L d μ ==∗ (gas G L d μ ∗ gas {k} L' d μ) := by
  iintro Hk H
  imod gas_adopt (L := L') h k d μ $$ Hk with Hk
  imodintro
  iframe

/-- The bill takes a new obligation, whose unit of fuel is its own gas and a unit of any depth,
for the thread that the obligation moves to. -/
theorem gas_part_unit {ℓ L' : Layer} (h : L' < ℓ) (k : OblId) (d' : Depth) {d : Depth}
    {μ : Measure} :
    Obl.fuel (PROP := IProp GF) k ℓ 1 ⊢
      gas G L d μ ==∗ (gas G L d μ ∗ gas {k} L' d μ ∗ unit {k} L' d') := by
  have hk : Obl.fuel (PROP := IProp GF) k ℓ 1 ⊢ |==> (gas {k} L' d μ ∗ unit {k} L' d') :=
    (fund_adopt h k (d.unit * μ + d'.unit)).trans (BIUpdate.mono (fund_add _ _).1)
  iintro Hk H
  imod hk $$ Hk with ⟨Hk, HU⟩
  imodintro
  iframe

/-! ## Clocks -/

/-- A paid loop starts a clock at any rank and pays the first pass. -/
theorem paid_loop (κ : Cost) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) :
    paid (GF := GF) G L (.loop κ) ⊢ |==> (clock G L κ hwf a ∗ paid G L κ) :=
  fund_mul κ.measure (Measure.embed_lt_large hwf a)

/-- A step down the rank pays one pass. -/
theorem clock_tick (κ : Cost) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A}
    (h : r a' a) :
    clock (GF := GF) G L κ hwf a ⊢ |==> (clock G L κ hwf a' ∗ paid G L κ) :=
  fund_mul κ.measure (Measure.embed_lt_embed hwf h)

/-- A unit starts a clock at any rank, for passes whose calls are of lower depths, and pays the
first pass. -/
theorem unit_clock {D : Depth} (κ : Cost) (h : κ.Below D) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    unit (GF := GF) G L D ⊢ |==> (clock G L κ hwf a ∗ paid G L κ) :=
  (pay (.loop κ) h).trans ((BIUpdate.mono (paid_loop κ hwf a)).trans BIUpdate.trans)

/-! ## The entry of a function -/

/-- The entry of a function that calls functions of the depths `ds`: the gas of its body. -/
theorem enter {ds : List Depth} :
    unit (GF := GF) G L (Depth.above ds) ⊢ |==> gas G L (Depth.inner ds) ℵ :=
  unit_gas (Depth.inner_lt_above ds)

/-- The entry of a function that keeps the unit of one call apart from its gas: the gas may move
to a lower layer, and the call stays at the function's own. -/
theorem enter_keep {ds : List Depth} {d : Depth} (h : d < Depth.above ds) :
    unit (GF := GF) G L (Depth.above ds) ⊢ |==> (unit G L d ∗ gas G L (Depth.inner ds) ℵ) :=
  (pay (.seq (.call d) (.gas (Depth.inner ds)))
    ⟨h, Cost.gas_below (Depth.inner_lt_above ds)⟩).trans (BIUpdate.mono (paid_seq _ _).1)

/-- The entry of a function that waits: each pass has the gas of the body. -/
theorem enter_wait {ds : List Depth} :
    unit (GF := GF) G L (Depth.above ds) ⊢ |==> paid G L (.wait (.gas (Depth.inner ds))) :=
  pay (.wait (.gas (Depth.inner ds))) (Cost.gas_below (Depth.inner_lt_above ds))

/-- The entry of a function that runs code and then waits: the gas of the code in front of the
wait, and a wait whose passes each have the gas of the body. -/
theorem enter_wait_gas {ds : List Depth} :
    unit (GF := GF) G L (Depth.above ds) ⊢
      |==> (gas G L (Depth.inner ds) ℵ ∗ paid G L (.wait (.gas (Depth.inner ds)))) :=
  (pay (.seq (.gas (Depth.inner ds)) (.wait (.gas (Depth.inner ds))))
    ⟨Cost.gas_below (Depth.inner_lt_above ds), Cost.gas_below (Depth.inner_lt_above ds)⟩).trans
    (BIUpdate.mono (paid_seq _ _).1)

/-- The entry of a function that loops on a rank: each pass has the gas of the body. -/
theorem enter_loop {ds : List Depth} {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) :
    unit (GF := GF) G L (Depth.above ds) ⊢
      |==> (clock G L (.gas (Depth.inner ds)) hwf a ∗ gas G L (Depth.inner ds) ℵ) :=
  unit_clock (.gas (Depth.inner ds)) (Cost.gas_below (Depth.inner_lt_above ds)) hwf a

/-! ## Waits -/

/-- A wait whose passes each have the gas of code of any size. -/
theorem gas_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < L) (Q : IProp GF) {d : Depth} :
    paid G L (.wait (.gas d)) ⊢ Wit.layer k ℓ -∗
      □ ((Wit.cred k 1 ==∗ Q) ==∗ gas G L d ℵ -∗ Q) -∗ |==> Q :=
  paid_wait_ind k h Q

/-- A wait for a grant of the fairness witness `kw`: each pass has the gas of the body. -/
theorem gas_fair_ind (kw : FairWitId) (α : Fuel) (Q : IProp GF) {d : Depth} :
    paid G L (.wait (.gas d)) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ gas G L d ℵ -∗ Q) -∗ |==> Q :=
  paid_fair_ind kw α Q

/-! ## New obligations -/

/-- A new obligation of the layer `ℓ`, with one unit of fuel and its own gas of the depth `d`, at
its own layer. -/
theorem new_gas {Expr State Event : Type} [InvGS GF] [TemporalGS Expr State Event GF.I GF.G]
    [StateInterp Expr State Event (IProp GF)] [TemporalInterp Expr State Event (IProp GF)]
    (E : CoPset)
    (p : Parent) (K B : OblIds) (ℓ : Layer) (d : Depth) :
    Par.le (PROP := IProp GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ 1 ∗ gas {k} ℓ d ℵ ∗ Wit.layer k ℓ :=
  new_paid E p K B ℓ (.gas d)

end Lantana.Budget

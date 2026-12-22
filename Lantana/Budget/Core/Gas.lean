/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Fund

/-! # Gas and clocks

`Budget.gas D L d μ` holds a unit of the depth `d` for each step of code of a size below `μ`; a
step or a call takes one unit when the code that is left is smaller.  `Budget.clock` pays one pass
of a loop for each step down a well-founded rank.  `Budget.enter` and its variants start a
function that calls functions of the depths of a list.  Gas and clocks are funds and have the
rank zero.
See `docs/budget.md`, §6.

## Main statements
`Budget.gas`, `Budget.clock`, `Budget.gas_step`, `Budget.gas_call`, `Budget.gas_part`,
`Budget.clock_tick`, `Budget.enter`, `Budget.gas_wait_ind`, `Budget.gas_fair_ind`,
`Budget.new_gas` -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Ordinals (Ordinal)
open scoped Lantana.Measure Ordinals.Ordinal

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [Model.ModelIn Idx B]

/-- A unit of the depth `d` for each step of code of a size below `μ`. -/
def gas (D : OblIds) (L : Layer) (d : Depth) (μ : Measure) : iProp B GF :=
  fund D L (d.unit * μ)

/-- Gas is a fund, of the rank zero. -/
instance gas_hasRank (D : OblIds) (L : Layer) (d : Depth) (μ : Measure) :
    HasRank (gas D L d μ : iProp B GF) Rank.zero := by
  unfold gas; infer_instance

/-- A clock at the rank `a`: the cost `κ` of one pass for each step down. -/
def clock (D : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) : iProp B GF :=
  fund D L (κ.measure * ⟪hwf, a⟫)

/-- A clock is a fund, of the rank zero. -/
instance clock_hasRank (D : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) : HasRank (clock D L κ hwf a : iProp B GF) Rank.zero := by
  unfold clock; infer_instance

/-- Gas is the fund of a unit for each step. -/
instance gas_isFund (D : OblIds) (L : Layer) (d : Depth) (μ : Measure) :
    IsFund (gas D L d μ : iProp B GF) D L (no_index (d.unit * μ)) := ⟨.rfl⟩

/-- The paid gas of a depth is the gas of the size `ℵ`. -/
instance paid_gas_isFund (D : OblIds) (L : Layer) (d : Depth) :
    IsFund (paid D L (.gas d) : iProp B GF) D L (no_index (d.unit * ℵ)) := ⟨.rfl⟩

/-- A clock is the fund of a pass for each step down. -/
instance clock_isFund (D : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    IsFund (clock D L κ hwf a : iProp B GF) D L (no_index (κ.measure * ⟪hwf, a⟫)) := ⟨.rfl⟩

-- `P` of `FromAssumption p .in P Q` is an input, which the check of the order of synthesis takes
-- for an output.
set_option synthInstance.checkSynthOrder false in
/-- Gas is another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) fromAssumption_gas (p : Bool) (P : iProp B GF) (D : OblIds)
    (L : Layer) (d : Depth) (μ : Measure) [hP : IsFund P D L (d.unit * μ)] :
    FromAssumption p .in P (gas D L d μ) :=
  hP.fromAssumption (gas_isFund D L d μ)

/-- Gas is framed by another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) frame_gas (p : Bool) (R : iProp B GF) (D : OblIds) (L : Layer)
    (d : Depth) (μ : Measure) [hR : IsFund R D L (d.unit * μ)] : Frame p R (gas D L d μ) emp :=
  hR.frame (gas_isFund D L d μ)

-- `P` of `FromAssumption p .in P Q` is an input, which the check of the order of synthesis takes
-- for an output.
set_option synthInstance.checkSynthOrder false in
/-- A clock is another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) fromAssumption_clock (p : Bool) (P : iProp B GF) (D : OblIds)
    (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    [hP : IsFund P D L (κ.measure * ⟪hwf, a⟫)] : FromAssumption p .in P (clock D L κ hwf a) :=
  hP.fromAssumption (clock_isFund D L κ hwf a)

/-- A clock is framed by another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) frame_clock (p : Bool) (R : iProp B GF) (D : OblIds) (L : Layer)
    (κ : Cost) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    [hR : IsFund R D L (κ.measure * ⟪hwf, a⟫)] : Frame p R (clock D L κ hwf a) emp :=
  hR.frame (clock_isFund D L κ hwf a)

variable {D : OblIds} {L : Layer}

/-! ## Gas -/

theorem paid_gas (d : Depth) : paid D L (.gas d) ⊣⊢@{iProp B GF} gas D L d ℵ := .rfl

theorem unit_gas {d' d : Depth} (h : d' < d) : unit D L d ⊢@{iProp B GF} |==> gas D L d' ℵ :=
  pay (.gas d') (Cost.gas_below h)

theorem gas_take {d : Depth} {μ' μ : Measure} (h : μ' < μ) :
    gas D L d μ ⊢@{iProp B GF} |==> (gas D L d μ' ∗ unit D L d) :=
  fund_mul d.unit h

theorem gas_pay {d : Depth} {μ' μ : Measure} (h : μ' < μ) (κ : Cost) (hκ : κ.Below d) :
    gas D L d μ ⊢@{iProp B GF} |==> (gas D L d μ' ∗ paid D L κ) := by
  iintro H
  imod gas_take h $$ H with ⟨H, HU⟩
  imod pay κ hκ $$ HU with HP
  imodintro
  iframe

theorem gas_step {d : Depth} {μ' μ : Measure} (h : μ' < μ) :
    gas D L d μ ⊢@{iProp B GF} |==> (gas D L d μ' ∗ Obl.fuels D 1) :=
  (gas_pay h (.steps 1) trivial).trans (BIUpdate.mono (sep_mono_right (paid_steps 1)))

theorem gas_call {L' : Layer} {d' d : Depth} {μ' μ : Measure} (h : μ' < μ) (hL : L' ≤ L)
    (hd : d' ≤ d) :
    gas D L d μ ⊢@{iProp B GF} |==> (gas D L d μ' ∗ unit D L' d') := by
  iintro H
  imod gas_take h $$ H with ⟨H, HU⟩
  imod unit_mono hL hd $$ HU with HU
  imodintro
  iframe

theorem gas_layer_mono {L' : Layer} (h : L' ≤ L) (d : Depth) (μ : Measure) :
    gas D L d μ ⊢@{iProp B GF} |==> gas D L' d μ :=
  fund_layer_mono h _

theorem gas_subset {K K' : OblIds} (d : Depth) (μ : Measure) (h : K' ⊆ K) :
    gas K L d μ ⊢@{iProp B GF} gas K' L d μ :=
  fund_subset _ h

theorem gas_union (K₁ K₂ : OblIds) (d : Depth) (μ : Measure) :
    gas K₁ L d μ ⊢@{iProp B GF} gas K₂ L d μ -∗ gas (K₁ ∪ K₂) L d μ :=
  fund_union K₁ K₂ _

theorem gas_erase (k : OblId) (d : Depth) (μ : Measure) :
    gas D L d μ ⊢@{iProp B GF} gas (D.erase k) L d μ :=
  fund_subset _ fun _ hx => (Std.ExtTreeSet.mem_erase.mp hx).2

theorem gas_diff (K : OblIds) (d : Depth) (μ : Measure) :
    gas D L d μ ⊢@{iProp B GF} gas (D \ K) L d μ :=
  fund_subset _ LawfulSet.diff_subset_left

theorem gas_adopt {ℓ : Layer} (h : L < ℓ) (k : OblId) (d : Depth) (μ : Measure) :
    Obl.fuel k ℓ 1 ⊢@{iProp B GF} |==> gas {k} L d μ :=
  fund_adopt h k _

/-- The bill takes a new obligation, whose unit of fuel is its own gas at any layer below it, of
the depth and the size of the gas of the bill. -/
theorem gas_part {ℓ L' : Layer} (h : L' < ℓ) (k : OblId) {d : Depth} {μ : Measure} :
    Obl.fuel k ℓ 1 ⊢@{iProp B GF} gas D L d μ ==∗ (gas D L d μ ∗ gas {k} L' d μ) := by
  iintro Hk H
  imod gas_adopt (L := L') h k d μ $$ Hk with Hk
  imodintro
  iframe

/-- The bill takes a new obligation, whose unit of fuel is its own gas and a unit of any depth,
for the thread that the obligation moves to. -/
theorem gas_part_unit {ℓ L' : Layer} (h : L' < ℓ) (k : OblId) (d' : Depth) {d : Depth}
    {μ : Measure} :
    Obl.fuel k ℓ 1 ⊢@{iProp B GF}
      gas D L d μ ==∗ (gas D L d μ ∗ gas {k} L' d μ ∗ unit {k} L' d') := by
  have hk : Obl.fuel k ℓ 1 ⊢@{iProp B GF} |==> (gas {k} L' d μ ∗ unit {k} L' d') :=
    (fund_adopt h k (d.unit * μ + d'.unit)).trans (BIUpdate.mono (fund_add _ _).1)
  iintro Hk H
  imod hk $$ Hk with ⟨Hk, HU⟩
  imodintro
  iframe

/-! ## Clocks -/

theorem paid_loop (κ : Cost) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) :
    paid D L (.loop κ) ⊢@{iProp B GF} |==> (clock D L κ hwf a ∗ paid D L κ) :=
  fund_mul κ.measure (Measure.embed_lt_large hwf a)

theorem clock_tick (κ : Cost) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A}
    (h : r a' a) :
    clock D L κ hwf a ⊢@{iProp B GF} |==> (clock D L κ hwf a' ∗ paid D L κ) :=
  fund_mul κ.measure (Measure.embed_lt_embed hwf h)

theorem unit_clock {d : Depth} (κ : Cost) (h : κ.Below d) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    unit D L d ⊢@{iProp B GF} |==> (clock D L κ hwf a ∗ paid D L κ) :=
  (pay (.loop κ) h).trans ((BIUpdate.mono (paid_loop κ hwf a)).trans BIUpdate.trans)

/-! ## The entry of a function -/

/-- The entry of a function that calls functions of the depths `ds`: the gas of its body. -/
theorem enter {ds : List Depth} :
    unit D L (Depth.above ds) ⊢@{iProp B GF} |==> gas D L (Depth.inner ds) ℵ :=
  unit_gas (Depth.inner_lt_above ds)

/-- The entry of a function that keeps the unit of one call apart from its gas: the gas may move
to a lower layer, and the call stays at the function's own. -/
theorem enter_keep {ds : List Depth} {d : Depth} (h : d < Depth.above ds) :
    unit D L (Depth.above ds) ⊢@{iProp B GF}
      |==> (unit D L d ∗ gas D L (Depth.inner ds) ℵ) :=
  (pay (.seq (.call d) (.gas (Depth.inner ds)))
    ⟨h, Cost.gas_below (Depth.inner_lt_above ds)⟩).trans (BIUpdate.mono (paid_seq _ _).1)

/-- The entry of a function that waits: each pass has the gas of the body. -/
theorem enter_wait {ds : List Depth} :
    unit D L (Depth.above ds) ⊢@{iProp B GF}
      |==> paid D L (.wait (.gas (Depth.inner ds))) :=
  pay (.wait (.gas (Depth.inner ds))) (Cost.gas_below (Depth.inner_lt_above ds))

/-- The entry of a function that runs code and then waits: the gas of the code in front of the
wait, and a wait whose passes each have the gas of the body. -/
theorem enter_wait_gas {ds : List Depth} :
    unit D L (Depth.above ds) ⊢@{iProp B GF}
      |==> (gas D L (Depth.inner ds) ℵ ∗ paid D L (.wait (.gas (Depth.inner ds)))) :=
  (pay (.seq (.gas (Depth.inner ds)) (.wait (.gas (Depth.inner ds))))
    ⟨Cost.gas_below (Depth.inner_lt_above ds), Cost.gas_below (Depth.inner_lt_above ds)⟩).trans
    (BIUpdate.mono (paid_seq _ _).1)

/-- The entry of a function that loops on a rank: each pass has the gas of the body. -/
theorem enter_loop {ds : List Depth} {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) :
    unit D L (Depth.above ds) ⊢@{iProp B GF}
      |==> (clock D L (.gas (Depth.inner ds)) hwf a ∗ gas D L (Depth.inner ds) ℵ) :=
  unit_clock (.gas (Depth.inner ds)) (Cost.gas_below (Depth.inner_lt_above ds)) hwf a

/-! ## Waits -/

theorem gas_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < L) (Q : iProp B GF) {d : Depth} :
    paid D L (.wait (.gas d)) ⊢ Wit.layer k ℓ -∗
      □ ((Wit.cred k 1 ==∗ Q) ==∗ gas D L d ℵ -∗ Q) -∗ |==> Q :=
  paid_wait_ind k h Q

theorem gas_fair_ind (kw : FairWitId) (α : Fuel) (Q : iProp B GF) {d : Depth} :
    paid D L (.wait (.gas d)) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ gas D L d ℵ -∗ Q) -∗ |==> Q :=
  paid_fair_ind kw α Q

/-! ## New obligations -/

section New

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}
variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Iris.ProgramLogic.Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- A new obligation of the layer `ℓ`, with one unit of fuel and its own gas of the depth `δ`, at
its own layer. -/
theorem new_gas (E : NSet Name) (p : Parent) (K D : OblIds) (ℓ : Layer) (δ : Depth) :
    Par.le p ℓ ⊢@{iProp B GF} Par.kids p K -∗ Par.bill p D -∗
      mupd β d E E iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ 1 ∗
        gas {k} ℓ δ ℵ ∗ Wit.layer k ℓ) :=
  new_paid E p K D ℓ (.gas δ)

end New

end Lantana.Budget

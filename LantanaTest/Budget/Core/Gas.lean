/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Gas

/-! # Tests of gas and clocks

At any base with the model: the entry of a function, then steps and a call, each with less code
left; the bill takes a new obligation with its own gas; a clock pays a pass for each step down;
the waits for an obligation and for a fairness witness whose passes each have the gas of the
body; a new obligation with its own gas, under any bound at any decoder; gas, clocks and seeds
have the rank zero, so an invariant holds them.
See `Lantana/Budget/Core/Gas.lean` and `docs/budget.md`, §6. -/

namespace LantanaTest.Budget.Gas

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex Lantana Lantana.Budget
open Ordinals (Ordinal)
open scoped Lantana.Measure

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [Model.ModelIn Idx B] {D : OblIds} {L : Layer}

/-! ## Gas -/

/-- The entry of a function that calls a function of the depth `d`: a step of the body, the call
at a lower layer, and a last step, each leaving less code. -/
example (d : Depth) (L' : Layer) (hL : L' ≤ L) :
    unit D L (Depth.above [d]) ⊢@{iProp B GF}
      |==> (Obl.fuels D 1 ∗ unit D L' d ∗ Obl.fuels D 1) := by
  have hd : d ≤ Depth.inner [d] := by depth_le
  iintro H
  imod enter $$ H with H
  imod gas_step (Measure.natCast_lt_large 2) $$ H with ⟨H, F₁⟩
  imod gas_call (Measure.natCast_lt_natCast (show 1 < 2 by omega)) hL hd $$ H with ⟨H, HU⟩
  imod gas_step (Measure.natCast_lt_natCast (show 0 < 1 by omega)) $$ H with ⟨-, F₂⟩
  imodintro
  iframe

/-- The bill takes a new obligation of the layer `3`, whose unit of fuel is its gas at the
layer `2`. -/
example (k : OblId) (d : Depth) (μ : Measure) :
    Obl.fuel k 3 1 ∗ gas D 2 d μ ⊢@{iProp B GF} |==> gas (D.insert k) 2 d μ := by
  iintro ⟨Hk, H⟩
  imod gas_part (L' := 2) (by layer_lt) k $$ Hk H with ⟨H, Hk⟩
  rw [insert_eq_singleton_union_extTreeSet]
  iapply gas_union {k} D d μ $$ Hk H

/-- The entry takes a paid call, and the paid gas of a depth passes for the gas of the size `ℵ`. -/
example (ds : List Depth) :
    paid D L (.call (Depth.above ds)) ⊢@{iProp B GF} |==> paid D L (.gas (Depth.inner ds)) := by
  iintro HB
  imod enter $$ HB with HGas
  imodintro
  iexact HGas

/-- A step from a paid gas. -/
example (d : Depth) :
    paid D L (.gas d) ⊢@{iProp B GF} |==> (gas D L d 1 ∗ Obl.fuels D 1) := by
  iintro HG
  iapply gas_step (Measure.natCast_lt_large 1) $$ HG

/-! ## Clocks -/

/-- A loop on a counter at `2`: the unit pays the clock and a first pass, and a step down pays a
second pass. -/
example (κ : Cost) (d : Depth) (h : κ.Below d) :
    unit D L d ⊢@{iProp B GF}
      |==> (paid D L κ ∗ paid D L κ ∗ clock D L κ Nat.lt_wfRel.wf 1) := by
  iintro H
  imod unit_clock κ h Nat.lt_wfRel.wf 2 $$ H with ⟨C, P₁⟩
  imod clock_tick κ Nat.lt_wfRel.wf (a' := 1) (a := 2) Nat.one_lt_two $$ C with ⟨C, P₂⟩
  imodintro
  iframe

/-! ## Waits -/

/-- A function that waits for an obligation `k` below its layer: each pass has the gas of the
body, and a credit of `k` starts the next pass. -/
example (k : OblId) {ℓ : Layer} (h : ℓ < L) (ds : List Depth) (Q : iProp B GF) :
    unit D L (Depth.above ds) ⊢ Wit.layer k ℓ -∗
      □ ((Wit.cred k 1 ==∗ Q) -∗ gas D L (Depth.inner ds) ℵ -∗ Q) -∗ |==> Q := by
  iintro H #Hl #Hpass
  imod enter_wait $$ H with H
  iapply gas_wait_ind k h Q $$ H Hl
  imodintro
  iintro Hnext
  imodintro
  iintro HG
  iapply Hpass $$ Hnext HG

/-- A function that waits for a grant of the fairness witness `kw`: each pass has the gas of the
body, and a credit of `kw` starts the next pass. -/
example (kw : FairWitId) (f : Idx) (e : Nat) (ds : List Depth) (Q : iProp B GF) :
    unit D L (Depth.above ds) ⊢ Fair.wit kw f e -∗
      □ ((Fair.cred kw 1 ==∗ Q) -∗ gas D L (Depth.inner ds) ℵ -∗ Q) -∗ |==> Q := by
  iintro H Hw #Hpass
  imod enter_wait $$ H with H
  icases Fair.fuels_init kw f e $$ Hw with ⟨%α, Hα⟩
  iapply gas_fair_ind kw α Q $$ H Hα
  imodintro
  iintro Hnext
  imodintro
  iintro HG
  iapply Hpass $$ Hnext HG

/-! ## New obligations -/

section New

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}
variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Iris.ProgramLogic.Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- A thread creates an obligation of the layer `1` with its own gas, which joins the gas of the
bill. -/
example (E : NSet Name) (i : ThreadId) (K : OblIds) (δ : Depth) :
    thKids i K ∗ thCarriers i D ∗ gas D 1 δ ℵ ⊢@{iProp B GF}
      mupd β d E E iprop(∃ k : OblId, thKids i (K.insert k) ∗ thCarriers i (D.insert k) ∗
        gas (D.insert k) 1 δ ℵ) := by
  iintro ⟨Hk, HD, H⟩
  ihave Hl := Par.le_thread (B := B) (GF := GF) i 1
  imod new_gas E (.thread i) K D 1 δ $$ Hl Hk HD with ⟨%k, %-, Hk, HD, -, -, -, Hg, -⟩
  imodintro
  iexists k
  iframe Hk HD
  rw [insert_eq_singleton_union_extTreeSet]
  iapply gas_union {k} D δ ℵ $$ Hg H

end New

/-! ## Ranks -/

/-- Gas, clocks and seeds have the rank zero, so an invariant holds them, under any bound that
has the rank zero. -/
example {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U] {β : Bound Ordinal.{2}}
    [RankIn Rank.zero β] {Dc : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF}
    [ReadsNative Dc] (E N : NSet Name) [InfiniteNames N] (d : Depth) (κ : Cost) (a : Nat) :
    gas D L d ℵ ∗ clock D L κ Nat.lt_wfRel.wf a ∗ seed D L ⊢@{iProp B GF}
      fupd β (dec Dc) E E
        (invP N iprop(gas D L d ℵ ∗ clock D L κ Nat.lt_wfRel.wf a ∗ seed D L)) :=
  invP_alloc N

end LantanaTest.Budget.Gas

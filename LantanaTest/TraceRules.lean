/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace

/-! Tests for the rules of the temporal formulas (`Lantana.Trace.TemporalFormulaRules`), over any
world with the instances of the trace layer and two propositions `A`, `B` of rank zero: the life
of a flag, an always holding half of an until on `k` or its discharge (allocate `k` and the
until, split it, allocate the always with one half; open the always, join the halves, discharge
`k` with `B`, close with the right disjunct), with the ranks of the formulas found by instance
search; and `iinv` on an always. -/

namespace LantanaTest.TraceRules

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [InvDomain GF]
  [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [StateInterpRank Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

section Flag
variable (N N' : Namespace) (A B : IProp GF) [HasRank A Rank.zero] [HasRank B Rank.zero]

/-- The body of the flag's always: half of the until on `k`, or its discharge. -/
noncomputable abbrev flagBody (k : OblId) : IProp GF :=
  iprop(untilI (Expr := Expr) (State := State) N' k (1 : Qp).half A B ∨ (Obl.discharged k ∗ B))

/-- The body is at rank `succ zero`, the rank of the until; the always at `succ (succ zero)`. -/
example (k : OblId) :
    HasRank (flagBody (Expr := Expr) (State := State) N' A B k) (Rank.succ Rank.zero) :=
  inferInstance

example (k : OblId) :
    HasRank (alwaysI (Expr := Expr) (State := State) N
      (flagBody (Expr := Expr) (State := State) N' A B k)) (Rank.succ (Rank.succ Rank.zero)) :=
  inferInstance

variable [InDomain GF Rank.zero] [InDomain GF (Rank.succ Rank.zero)]

/-- The life of the flag: `k` and the until are allocated, the always holds one half; then the
always is opened, the halves are joined, `k` is discharged with `B` and the always is closed
with the discharge. -/
example (E : CoPset) (p : Parent) (K C : OblIds) (ℓ : Layer) (μ : Measure) (hN : ↑N ⊆ E)
    (hN' : ↑N' ⊆ E \ ↑N) :
    Par.le (GF := GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p C -∗ A -∗ B -∗
      |={E}=>m ∃ k, Par.kids p ((K.insert k).erase k) ∗ Obl.discharged k ∗
        alwaysI (Expr := Expr) (State := State) N
          (flagBody (Expr := Expr) (State := State) N' A B k) := by
  iintro #Hle Kp HC HA HB
  imod untilI_alloc (Expr := Expr) (State := State) p K C ℓ μ $$ Hle Kp HC
    with ⟨%k, %hk, Kp, HC, Kk, -, -, H⟩
  imod H $$ %E %N' %A %B %_ %_ %_ %inferInstance %inferInstance %inferInstance %inferInstance HA
    with U
  icases untilI_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
    (Qp.half_add_half 1).symm $$ U with ⟨U₁, U₂⟩
  imod alwaysI_alloc (N := N) (P := flagBody (Expr := Expr) (State := State) N' A B k)
    $$ [U₁] with #HI
  · ileft
    iexact U₁
  imod alwaysI_acc hN $$ HI with ⟨Hb, Hclose⟩
  icases Hb with (U₁ | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ U₂ Hd
  ihave U := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ U₁ U₂
  imod untilI_discharge hN' $$ U with ⟨HA, Hdis⟩
  imod Hdis $$ %p %(K.insert k) %Std.ExtTreeSet.mem_insert_self Kp Kk HB %_ with H
  imod H with ⟨HB, Kp, #Hd⟩
  imod Hclose $$ [HB] with -
  · iright
    iframe Hd HB
  imodintro
  iexists k
  iframe Kp Hd
  iexact HI

/-- `iinv` on an always, under a fancy update: the body is taken out and put back. -/
example (E : CoPset) (hN : ↑N ⊆ E) :
    alwaysI (Expr := Expr) (State := State) N A ⊢ (A -∗ A ∗ B) -∗ |={E}=> B := by
  iintro #HI H
  iinv HI with HA Hclose
  icases H $$ HA with ⟨HA, HB⟩
  imod Hclose $$ HA with -
  imodintro
  iexact HB

end Flag

end LantanaTest.TraceRules

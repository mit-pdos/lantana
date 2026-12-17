/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.ProofMode
public import Lantana.HeapLang.TemporalLaws
public import Lantana.HeapLang.Ranks
public import Lantana.Trace
public import Lantana.HeapLang.Examples.Cameras

/-! # Lemmas shared by the examples

Big separating conjunctions over two obligations, halves and quarters of a points-to, halves of
a ghost map element, and the termination of a thread that discharges a `finallyI` on its own obligation with
its final expression (`threadExpr_terminate_finally`). The cameras of the examples, the
allocation of HeapLang's ghost state and the pieces of the initial threads are in
`Lantana/HeapLang/Examples/Cameras.lean`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.HeapLang Lantana.Language

/-! ## Sets of two obligations -/

/-- A big separating conjunction over a set of two obligations. -/
theorem bigSepS_pair {PROP : Type _} [BI PROP] {Φ : OblId → PROP} {a b : OblId} (h : a ≠ b) :
    ([∗set] y ∈ ({a, b} : OblIds), Φ y) ⊣⊢ Φ a ∗ Φ b := by
  rw [show ({a, b} : OblIds) = ({b} : OblIds).insert a from rfl,
    Iris.Std.insert_eq_singleton_union_extTreeSet]
  refine (BigSepS.bigSepS_union fun x ⟨ha, hb⟩ => h ?_).trans
    (sep_congr BigSepS.bigSepS_singleton BigSepS.bigSepS_singleton)
  rw [Iris.Std.LawfulSet.mem_singleton] at ha hb
  exact ha.symm.trans hb

/-! ## Parts of a points-to -/

section PointsTo
variable {GF : WorldSig} [HeapStateGS GF]

/-- A points-to is two halves. -/
theorem pointsTo_halves (l : Loc) (v : Option Val) :
    l ↦ v ⊣⊢@{IProp GF} l ↦{.own (1 : Qp).half} v ∗ l ↦{.own (1 : Qp).half} v := by
  have h := (inferInstance : Fractional fun q => (l ↦{.own q} v : IProp GF)).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- A points-to is a quarter and three quarters. -/
theorem pointsTo_quarters (l : Loc) (v : Option Val) :
    l ↦ v ⊣⊢@{IProp GF} l ↦{.own Qp.quarter} v ∗ l ↦{.own Qp.threeQuarters} v := by
  have h := (inferInstance : Fractional fun q => (l ↦{.own q} v : IProp GF)).fractional
    Qp.quarter Qp.threeQuarters
  rw [Qp.quarter_add_threeQuarters] at h
  exact h

end PointsTo

/-! ## Halves of a ghost map element -/

section GhostMap
variable {GF : WorldSig} {K V : Type _} {H : Type _ → Type _}
  [Iris.Std.LawfulFiniteMap H K] [GhostMapG GF K V H]

/-- A ghost map element is two halves. -/
theorem ghostMapElem_halves (γ : GName) (k : K) (v : V) :
    (γ ↪◯MAP[k] v) ⊣⊢@{IProp GF} (γ ↪◯MAP[k]{.own (1 : Qp).half} v) ∗
      (γ ↪◯MAP[k]{.own (1 : Qp).half} v) := by
  have h := (inferInstance : Fractional fun q => (γ ↪◯MAP[k]{.own q} v : IProp GF)).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

end GhostMap

/-! ## Terminating on a `finallyI` -/

section Terminate
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- Discharging a `finallyI` on the thread's final value: the thread then has no children and
terminates with its running handle. -/
theorem threadExpr_terminate_finally (i : ThreadId) (E : CoPset) (v : Val) (k : OblId)
    (N : Namespace) (hN : ↑N ⊆ E) :
    (threadExpr i [] (.val v) : IProp GF) ⊢ thActive i -∗ thKids i {k} -∗ oblKids k ∅ -∗
      finallyI N k 1 (threadExpr i [] (.val v)) -∗
      |={E}=>m threadExpr i [] (.val v) ∗ Th.done i := by
  iintro HT Ha HG Hk HF
  imod finallyI_discharge (.thread i) {k} hN (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
    $$ HG Hk HF HT with ⟨HT, HG, -⟩
  imod Th.terminate E i $$ Ha [HG] with #Hd
  · iapply Par.kids_congr _ $$ HG
    intro z
    simp only [Std.ExtTreeSet.mem_erase, Iris.Std.LawfulSet.mem_singleton,
      Std.ExtTreeSet.not_mem_empty]
    grind
  imodintro
  iframe HT
  iexact Hd

end Terminate

end Lantana.HeapLang.Examples

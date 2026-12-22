/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Handoff
public import Lantana.Budget.HeapLang.Lib.Task

/-! # The hand-off cell, paid by units

The specifications of `Lantana.HeapLang.Handoff` with a unit of a depth in place of fuel of a
measure. `send` and `receive` each have a depth (`sendDepth`, `receiveDepth`), and a call is paid
by one unit of it for each obligation of the bill of the thread, in fuel of any layer `L`; the
obligations of a sent task each carry a seed at the hand-off's layer. The receiver renews its
inbox on every pass as a new obligation of the layer `0` with its own gas of the depth of
`receive` (`Budget.new_gas`), a unit of which pays the next pass; it runs a task it takes with the
fuel of the task's container. The programs, the handle, its invariant, its guarantee and its
allocation are the hand-off's, and the tasks are `Task.isTask`.

## Main statements
`sendDepth`, `receiveDepth`, `send_spec`, `receive_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Handoff.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.Task (isTask)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.Measure

/-! ## The depths -/

/-- The depth of `send`, which calls nothing. -/
abbrev sendDepth : Depth := Depth.above []

/-- The depth of `receive`, which calls nothing of its own: the task runs with the fuel of its
container. -/
abbrev receiveDepth : Depth := Depth.above []

/-! ## The specifications -/

section Specs
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- Sending a task at the knowledge `G`: its obligations `K` move from their parent `p` into a new
container below the receiver's inbox, each paying a seed at the layer `ℓ` above the task's; the
call is paid by a unit of `sendDepth` for each obligation of the bill `D` of the thread. -/
theorem send_spec (L : Layer) (G : S.Know) (i : ThreadId) (D : OblIds) (b : Loc) (f a : Val)
    (p : Parent) (K K' : OblIds) (γ : GName) (ℓ : Layer) :
    l{{ thCarriers i D ∗ Budget.unit D L sendDepth ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗
        Budget.seed K ℓ ∗ b ↦{.own (Qp.half 1)} vNone ∗ isTask G ℓ f a K ∗ isHandoff b γ ℓ }}
      hl(v(&send) #b v(&f) v(&a)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K' \ K) }} := by
  lwp_start
  iintro ⟨HD, HB, HP, %hK, HFK, Hb, Htask, #Hh⟩ HΦ
  imod Budget.enter $$ HB with HGas
  ihave HFK := (Budget.seed_fuel ℓ).1 $$ HFK
  unfold send
  gas_pures
  gas_fuel HF
  unfold isHandoff
  iinv Hh with ⟨%g, (⟨Hb0, Gv, Kg, #Wg⟩ | ⟨%f', %a', %K'', Hb0, -⟩ | ⟨%f', %a', Hb0, -⟩)⟩ Hclose
  · icombine Hb Hb0 as Hb
    lwp_store
    lwp_value
    unfold isTask
    icases Htask with ⟨%ℓt, %hlt, %μ, Hrun⟩
    imod Obl.new (⊤ \ ↑alwaysN) (.obl g) ∅ ∅ ℓt (μ + 10) $$ [] Kg [] with
      ⟨%c, -, Kg, -, Kc, Ac, Fc, #Wc⟩
    · iapply Par.le_obl (ℓq := 0) g (Ordinal.zero_le ℓt) $$ Wg
    · iempintro
    imod Obl.move_obl_set (⊤ \ ↑alwaysN) p c K' ∅ K ℓt hK $$ Wc HP Kc [HFK] with ⟨-, HP, Kc⟩
    · iapply BigSepS.bigSepS_impl $$ HFK
      imodintro
      iintro %k %_ Hk
      iexists ℓ
      iframe Hk
      ipureintro
      exact hlt
    imodintro
    imod Hclose $$ [Hb Gv Kg Kc Ac Fc Hrun]
    · iexists g
      iright
      ileft
      iexists f, a, K
      iframe Hb Gv
      iexists c, ℓt, μ
      iframe Ac Fc Hrun
      isplitl [Kg]
      · iapply Par.kids_congr _ $$ Kg
        intro z
        simp
      isplitl [Kc]
      · iapply Par.kids_congr _ $$ Kc
        intro z
        simp
      ipureintro
      exact hlt
    imodintro
    iapply HΦ
    iframe HT HD HP
  · iexfalso
    ihave %h := pointsTo_agree $$ [Hb Hb0]
    · iframe Hb Hb0
    simp at h
  · iexfalso
    ihave %h := pointsTo_agree $$ [Hb Hb0]
    · iframe Hb Hb0
    simp at h

/-- Receiving: the receiver spins on the cell with the gas of its inbox `g`, which it renews at
every pass, a new obligation of the layer `0` whose gas gives the unit of the next pass; once a
task has been sent, it runs it with the fuel of the task's container, and ends with no children
and an empty bill. The first pass is paid by a unit of `receiveDepth` for `g`, in fuel of any
layer `L`. -/
theorem receive_spec (L : Layer) (i : ThreadId) (b : Loc) (g : OblId) (γ : GName) (ℓ : Layer) :
    l{{ thKids i {g} ∗ thCarriers i {g} ∗ Budget.unit {g} L receiveDepth ∗ Obl.assigned g 1 ∗
        (γ ↪VAR{.own (Qp.half 1)} g) ∗ isHandoff b γ ℓ }}
      hl(v(&receive) #b) @ i
    l{{ (v : Val), RET v; thKids i ∅ ∗ thCarriers i ∅ }} := by
  lwp_start
  iintro ⟨HK, HD, HB, Ag, Gv, #Hh⟩ HΦ
  imod Budget.unit_mono (L' := 0) (Ordinal.zero_le L) (Measure.le_refl _) $$ HB with HB
  lwp_cofix as IH generalizing %g
  imod Budget.enter $$ HB with HGas
  unfold receive
  gas_step
  lwp_bind hl(!#b)
  gas_fuel HF
  unfold isHandoff
  iinv Hh with
    ⟨%g₀, (⟨Hb, Gv₀, Kg, #Wg⟩ | ⟨%f, %a, %K, Hb, Gv₀, Htask⟩ | ⟨%f, %a, Hb, Gv₀⟩)⟩ Hclose
  · lwp_load
    lwp_value
    icombine Gv Gv₀ gives %⟨-, hg⟩
    subst hg
    imod Obl.discharge_leaf (⊤ \ ↑alwaysN) (.thread i) {g} g
      (Iris.Std.LawfulSet.mem_singleton.mpr rfl) $$ HK Kg Ag with ⟨HK, #Dg⟩
    imod Th.carriers_erase_discharged (⊤ \ ↑alwaysN) i {g} g $$ HD Dg with HD
    rw [OblIds.erase_singleton]
    imod Budget.new_gas (⊤ \ ↑alwaysN) (.thread i) ∅ ∅ 0 receiveDepth $$ [] HK HD with
      ⟨%g', -, HK, HD, Kg', Ag', -, HGas, #Wg'⟩
    · iapply Par.le_thread
    imod ghostVar_update_halves g' $$ [Gv Gv₀] with ⟨Gv, Gv₀⟩
    · iframe Gv Gv₀
    imodintro
    imod Hclose $$ [Hb Gv₀ Kg']
    · iexists g'
      ileft
      iframe Hb Gv₀ Kg' Wg'
    imodintro
    have hg' : ∀ z, z ∈ (∅ : OblIds).insert g' ↔ z ∈ ({g'} : OblIds) := fun z => by
      rw [OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton]
      simp
    ihave HK := Par.kids_congr hg' $$ HK
    ihave HD := Th.carriers_congr hg' $$ HD
    gas_step
    gas_step
    gas_step
    gas_unit HB
    iapply IH $$ %g' HT HK HD Ag' Gv HΦ HB
  · lwp_load
    lwp_value
    ihave ⟨Gv, %hg⟩ := ghostVar_combine_halves $$ [Gv Gv₀]
    · iframe Gv Gv₀
    subst hg
    icases Htask with ⟨%c, %ℓt, %μ, Kg, Kc, Ac, Fc, %hlt, Hrun⟩
    imod Obl.move_up (⊤ \ ↑alwaysN) (.thread i) {g} {g} g {c} c
      (Iris.Std.LawfulSet.mem_singleton.mpr rfl) (Iris.Std.LawfulSet.mem_singleton.mpr rfl) $$
      HK HD Kg with ⟨%hcg, HK, HD, Kg⟩
    rw [OblIds.erase_singleton]
    imod Obl.discharge_leaf (⊤ \ ↑alwaysN) (.thread i) _ g
      (OblIds.mem_insert.2 (.inr (Iris.Std.LawfulSet.mem_singleton.mpr rfl))) $$ HK Kg Ag with
      ⟨HK, #Dg⟩
    imod Th.carriers_erase_discharged (⊤ \ ↑alwaysN) i _ g $$ HD Dg with HD
    imodintro
    imod Hclose $$ [Hb Gv]
    · iexists g
      iright
      iright
      iexists f, a
      iframe Hb Gv
    imodintro
    have hc : ∀ z, z ∈ (({g} : OblIds).insert c).erase g ↔ z ∈ ({c} : OblIds) := fun z => by
      rw [OblIds.mem_erase, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton,
        Iris.Std.LawfulSet.mem_singleton]
      rw [Iris.Std.LawfulSet.mem_singleton] at hcg
      grind
    ihave HK := Par.kids_congr hc $$ HK
    ihave HD := Th.carriers_congr hc $$ HD
    icases (Obl.fuel_add c _ _ _).1 $$ Fc with ⟨Fμ, F10⟩
    ihave F10 := Obl.fuels_singleton c _ _ $$ F10
    ihave Fμ := (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g ℓt μ)).2 $$ Fμ
    iclear HGas
    lwp_pures
    iapply Sig.glwp_mupd
    lwp_apply Task.knownRuns_run G ℓt μ f a K i {c} (.obl c) K $$ [$Hrun $HK $HD $Fμ $Kc] with
      %v ⟨HT, HK, HD, Kc⟩
    · ipureintro
      exact fun _ h => h
    imod Obl.discharge_leaf ⊤ (.thread i) {c} c (Iris.Std.LawfulSet.mem_singleton.mpr rfl) $$
      HK [Kc] Ac with ⟨HK, #Dc⟩
    · iapply Par.kids_congr _ $$ Kc
      intro z
      simp
    imod Th.carriers_erase_discharged ⊤ i {c} c $$ HD Dc with HD
    rw [OblIds.erase_singleton]
    imodintro
    iapply HΦ
    iframe HT HK HD
  · iexfalso
    iapply ghostVar_full_false $$ [Gv Gv₀]
    iframe Gv Gv₀

end Specs

end Lantana.HeapLang.Handoff.Budgeted

end

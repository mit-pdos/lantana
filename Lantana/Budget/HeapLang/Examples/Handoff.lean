/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Handoff
public import Lantana.Budget.HeapLang.ProofMode

/-! # A handoff cell, with units

The handoff of `Lantana.HeapLang.Examples.Handoff` at a wait level `v`, for tasks of a depth `d`:
a task asks a unit of the depth `d` at the level `v` (`taskAt`), and the receiver's inboxes and
the containers of the tasks are obligations created at `v.oblLayer` with one unit of fuel.  The
invariant and its resources are restated with this fuel; `receive` has the depth above `d`.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Handoff.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `send`: it calls nothing. -/
abbrev sendDepth : Depth := Depth.above []

/-- The depth of `receive`, which runs a task of the depth `d`. -/
abbrev receiveDepth (d : Depth) : Depth := Depth.above [d]

/-! ## The invariant -/

section Invariant
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [FairChoices Idx]

/-- A task `f a` that discharges the obligations `K`, at the wait level `v` and of the depth `d`.
It receives the node and the bill `G` of the running thread, with a unit for each obligation of
the bill, and gives both back.  The obligations `K` are children of some parent `p`. -/
def taskAt (v : WaitLevel) (d : Depth) (P : IProp GF) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∀ (lc : Fuel) (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    l{{{ threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G v d ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗ P }}}
        hl(v(&f) v(&a)) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗ £ₒ lc ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K' \ K) }}})

instance taskAt_persistent (v : WaitLevel) (d : Depth) (P : IProp GF) (f a : Val) (K : OblIds) :
    Persistent (taskAt v d P f a K) := by
  unfold taskAt; infer_instance

/-- A task at the wait level `v` and of the depth `d`, with the resource `P` that it needs. -/
def isTask (v : WaitLevel) (d : Depth) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ P : IProp GF, P ∗ taskAt v d P f a K)

/-- The receiver `g`'s inbox. A sent task waits in a container `c` below the inbox; `c` holds
the task's obligations and one unit of fuel of the level `v`, for the receiver and the task. -/
def handoffTask (g : OblId) (v : WaitLevel) (d : Depth) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ (c : OblId) (P : IProp GF),
    oblKids g {c} ∗ oblKids c K ∗ Obl.assigned c 1 ∗ Obl.fuel c v.oblLayer 1 ∗ P ∗
      taskAt v d P f a K)

/-- The cell is empty (and the receiver's inbox `g`, of the level `v`, has no children), or it
holds a task sent to the inbox, or a task the receiver has taken. -/
def handoffInv (b : Loc) (γd : GName) (v : WaitLevel) (d : Depth) : IProp GF :=
  iprop(∃ g : OblId,
    (b ↦{.own (1 : Qp).half} some vNone ∗ (γd ↪VAR{.own (1 : Qp).half} g) ∗ oblKids g ∅ ∗
      Wit.layer g v.oblLayer) ∨
    (∃ (f a : Val) (K : OblIds), b ↦ some (vSome f a) ∗ (γd ↪VAR{.own (1 : Qp).half} g) ∗
      handoffTask g v d f a K) ∨
    (∃ f a : Val, b ↦ some (vSome f a) ∗ (γd ↪VAR g)))

/-- The handoff `b` (persistent). -/
def isHandoff (b : Loc) (γ : HandoffName) (v : WaitLevel) (d : Depth) : IProp GF :=
  alwaysI alwaysN (handoffInv b γ.γd v d)

instance isHandoff_persistent (b : Loc) (γ : HandoffName) (v : WaitLevel) (d : Depth) :
    Persistent (isHandoff (GF := GF) b γ v d) := by
  unfold isHandoff; infer_instance

theorem guar_handoffInv (b : Loc) (γd : GName) (v : WaitLevel) (d : Depth) :
    ⊢@{IProp GF} handoffInv b γd v d ⊨ₜ handoffInvTrSpec b := by
  unfold handoffInv handoffInvTrSpec
  exact IntoGuar.into_guar

/-- The invariant's guarantee as an instance. -/
instance guarOf_handoffInv (b : Loc) (γd : GName) (v : WaitLevel) (d : Depth) :
    GuarOf (handoffInv (GF := GF) b γd v d) (handoffInvTrSpec b) :=
  ⟨guar_handoffInv b γd v d⟩

theorem guar_isHandoff (b : Loc) (γ : HandoffName) (v : WaitLevel) (d : Depth) :
    ⊢@{IProp GF} isHandoff b γ v d ⊨ₜ □ₛ handoffInvTrSpec b := by
  unfold isHandoff
  exact IntoGuar.into_guar

/-- The handoff's guarantee as an instance, for the inference (and checking) of the guarantees
of formulas containing `isHandoff`. -/
instance guarOf_isHandoff (b : Loc) (γ : HandoffName) (v : WaitLevel) (d : Depth) :
    GuarOf (isHandoff (GF := GF) b γ v d) (□ₛ handoffInvTrSpec b) :=
  ⟨guar_isHandoff b γ v d⟩

/-- A handoff exists: its cell is trace-visible, its ghost name, level and depth are not. -/
theorem guar_exists_handoff :
    ⊢@{IProp GF} iprop(∃ (b : Loc) (γ : HandoffName) (v : WaitLevel) (d : Depth),
      isHandoff b γ v d) ⊨ₜ (∃ₛ b : Loc, □ₛ handoffInvTrSpec b) :=
  IntoGuar.into_guar

/-- The invariant is registered: a model update. The inbox `g` is an obligation of the level `v`
without children. -/
theorem isHandoff_initialize (E : CoPset) (b : Loc) (v : WaitLevel) (d : Depth) (g : OblId) :
    b ↦{.own (1 : Qp).half} some vNone ⊢ oblKids g ∅ -∗ Wit.layer g v.oblLayer -∗
      |={E}=>m ∃ γ : HandoffName, isHandoff (GF := GF) b γ v d ∗
        (γ.γd ↪VAR{.own (1 : Qp).half} g) := by
  iintro Hb Kg #Wg
  imod ghost_var_alloc g with ⟨%γ, Gv⟩
  icases ghostVar_halves γ g $$ Gv with ⟨Gv, Gv0⟩
  imod alwaysI_alloc (E := E) (N := alwaysN) (P := handoffInv b γ v d) $$ [Hb Kg Gv] with #HA
  · inext
    unfold handoffInv
    iexists g
    ileft
    iframe
    iexact Wg
  imodintro
  iexists ⟨γ⟩
  iframe Gv0
  unfold isHandoff
  iexact HA

end Invariant

/-! ## Specifications -/

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [FairChoices Idx]

/-- Sending a task: its obligations `K` move from their parent `p` into a new container below
the receiver's inbox, each paying one unit of fuel at a layer `ℓ` above the container's. -/
theorem send_spec (w : WaitLevel) (lc : Fuel) (i : ThreadId) (b : Loc) (f a : Val) (G : OblIds)
    (p : Parent) (K K' : OblIds) (γ : HandoffName) (v : WaitLevel) (d : Depth) (ℓ : Layer)
    (h : v.oblLayer < ℓ) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&send) #b v(&f) v(&a)) ∗ thCarriers i G ∗
          Budget.unit G w sendDepth ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗
          ([∗set] k ∈ K, Obl.fuel k ℓ 1) ∗ b ↦{.own (1 : Qp).half} some vNone ∗
          isTask v d f a K ∗ isHandoff b γ v d }}}
        hl(v(&send) #b v(&f) v(&a)) @ i
      l{{{ RET vUnit; threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G ∗
        Par.kids p (K' \ K) }}} := by
  iintro %Φ !> ⟨HT, HG, HB, HK, %hK, HFK, Hb, Htask, #Hh⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold send
  gas_step with Hlc : lc +ₕ 1
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  gas_fuel HF1
  unfold isHandoff
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := handoffInv b γ.γd v d)
    (fun _ _ => CoPset.mem_full) $$ Hh
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  iapply lwp_credit_later $$ Hc1
  inext
  unfold handoffInv
  icases Hinv with ⟨%g, (⟨Hb0, Gv, Kg, #Wg⟩ | ⟨%f', %a', %K'', Hb0, -⟩ | ⟨%f', %a', Hb0, -⟩)⟩
  · icombine Hb Hb0 as Hb
    iapply lwp_store (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF1 Hb]
    · iframe HT Hb
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨-, HG, -⟩, Hb⟩
    unfold isTask
    icases Htask with ⟨%P, HP, #Task⟩
    imod Obl.new (⊤ \ ↑alwaysN) (.obl g) ∅ ∅ v.oblLayer 1 $$ [] Kg [] with
      ⟨%c, -, Kg, -, Kc, Ac, Fc, #Wc⟩
    · iapply Par.le_obl (ℓq := v.oblLayer) g (Ordinals.Ordinal.le_refl _) $$ Wg
    · iempintro
    imod Obl.move_obl_set (⊤ \ ↑alwaysN) p c K' ∅ K v.oblLayer hK $$ Wc HK Kc [HFK] with
      ⟨-, HK, Kc⟩
    · iapply BigSepS.bigSepS_impl $$ HFK
      imodintro
      iintro %k %_ Hk
      iexists ℓ
      iframe Hk
      ipureintro
      exact h
    imod Hclose $$ [Hb Gv Kg Kc Ac Fc HP]
    · unfold vSome
      inext
      iexists g
      iright
      ileft
      iexists f, a, K
      iframe Hb Gv
      unfold handoffTask
      iexists c, P
      iframe Ac Fc HP
      isplitl [Kg]
      · iapply Par.kids_congr _ $$ Kg
        intro z
        simp
      isplitl [Kc]
      · iapply Par.kids_congr _ $$ Kc
        intro z
        simp
      · iexact Task
    imodintro
    rw [show (hl_val(#()) : Val) = vUnit from rfl]
    iapply HΦ
    iframe
  · iexfalso
    ihave %h := pointsTo_agree (l := b) $$ [Hb Hb0]
    · iframe
    simp [vNone, vSome] at h
  · iexfalso
    ihave %h := pointsTo_agree (l := b) $$ [Hb Hb0]
    · iframe
    simp [vNone, vSome] at h

/-- Receiving: the receiver spins on the cell with the gas of its inbox `g`, which it renews at
every iteration; once a task has been sent, it runs it with the gas of the task's container. The
loop is not claimed to terminate (with nothing sent it spins forever). -/
theorem receive_spec (w : WaitLevel) (lc : Fuel) (i : ThreadId) (b : Loc) (g : OblId)
    (γ : HandoffName) (v : WaitLevel) (d : Depth) (h : w ≤ v) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&receive) #b) ∗ thKids i {g} ∗ thCarriers i {g} ∗
          Budget.unit {g} w (receiveDepth d) ∗ Obl.assigned g 1 ∗
          (γ.γd ↪VAR{.own (1 : Qp).half} g) ∗ isHandoff b γ v d }}}
        hl(v(&receive) #b) @ i
      l{{{ (r : Val), RET r; threadExpr i C hl(&r) ∗ £ₒ lc ∗ thKids i ∅ ∗
        thCarriers i ∅ }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, Ag, Gv, #Hh⟩ HΦ
  iloeb as IH generalizing %g
  imod Budget.enter $$ HB with HGas
  unfold receive
  gas_step with Hlc : lc +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
  lwp_bind hl(!#b) HT
  gas_fuel HF1
  unfold isHandoff
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := handoffInv b γ.γd v d)
    (fun _ _ => CoPset.mem_full) $$ Hh
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  iapply lwp_credit_later $$ Hc1
  inext
  unfold handoffInv
  icases Hinv with
    ⟨%g₀, (⟨Hb, Gv₀, Kg, #Wg⟩ | ⟨%f, %a, %K, Hb, Gv₀, Htask⟩ | ⟨%f, %a, Hb, Gv₀⟩)⟩
  · iapply lwp_load (o := 0) (C := _ ++ C) (G := {g}) (R := ∅) $$ [HT HG HF1 Hb]
    · iframe HT Hb
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨-, HG, -⟩, Hb⟩
    ihave %hg := ghost_var_agree _ _ _ _ _ $$ Gv Gv₀
    subst g₀
    imod Obl.discharge_leaf (⊤ \ ↑alwaysN) (.thread i) {g} g
      (Iris.Std.LawfulSet.mem_singleton.mpr rfl) $$ HK Kg Ag with ⟨HK, #Dg⟩
    imod Th.carriers_erase_discharged (⊤ \ ↑alwaysN) i {g} g $$ HG Dg with HG
    imod Obl.new (⊤ \ ↑alwaysN) (.thread i) _ _ v.oblLayer 1 $$ [] HK HG with
      ⟨%g', -, HK, HG, Kg', Ag', Fg', #Wg'⟩
    · iapply Par.le_thread
    imod ghost_var_update_halves g' γ.γd g g $$ Gv Gv₀ with ⟨Gv, Gv₀⟩
    imod Hclose $$ [Hb Gv₀ Kg']
    · inext
      iexists g'
      ileft
      iframe
      iexact Wg'
    imodintro
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    ihave HK := Par.kids_congr (B := {g'}) ?_ $$ HK
    · intro z
      simp
    ihave HG := Th.carriers_congr (B := {g'}) ?_ $$ HG
    · intro z
      simp
    iclear HGas
    imod Budget.gas_adopt (WaitLevel.fundLayer_lt_oblLayer h) g' (receiveDepth d) ℵ $$ Fg'
      with HGas
    unfold vNone
    gas_step
    gas_step
    lwp_expr_simp
    gas_step
    lwp_expr_simp
    gas_unit HB
    iapply IH $$ %g' HT HK HG HB Ag' Gv HΦ
  · unfold handoffTask
    icases Htask with ⟨%c, %P, Kg, Kc, Ac, Fc, HP, #Task⟩
    iapply lwp_load (o := 0) (C := _ ++ C) (G := {g}) (R := ∅) $$ [HT HG HF1 Hb]
    · iframe HT Hb
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨-, HG, -⟩, Hb⟩
    icases ghostVar_combine_halves _ _ _ $$ [Gv Gv₀] with ⟨Gv, %hg⟩
    · iframe
    subst g₀
    imod Obl.move_up (⊤ \ ↑alwaysN) (.thread i) {g} {g} g {c} c
      (Iris.Std.LawfulSet.mem_singleton.mpr rfl) (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
      $$ HK HG Kg with ⟨%hcg, HK, HG, Kg⟩
    imod Obl.discharge_leaf (⊤ \ ↑alwaysN) (.thread i) _ g (by simp) $$ HK [Kg] Ag with ⟨HK, #Dg⟩
    · iapply Par.kids_congr _ $$ Kg
      intro z
      simp
    imod Th.carriers_erase_discharged (⊤ \ ↑alwaysN) i _ g $$ HG Dg with HG
    imod Hclose $$ [Hb Gv]
    · inext
      iexists g
      iright
      iright
      iexists f, a
      iframe
    imodintro
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    ihave HK := Par.kids_congr (B := {c}) ?_ $$ HK
    · intro z
      simp at hcg ⊢
      grind
    ihave HG := Th.carriers_congr (B := {c}) ?_ $$ HG
    · intro z
      simp at hcg ⊢
      grind
    iclear HGas
    imod Budget.gas_adopt (WaitLevel.fundLayer_lt_oblLayer Ordinals.Ordinal.le_rfl) c
      (Depth.inner [d]) ℵ $$ Fc with HGas
    unfold vSome
    gas_step
    gas_step
    gas_step
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    iapply lwp_mupd
    gas_unit HB : d
    unfold taskAt
    iapply Task $$ %(0 : Fuel) %i %({c} : OblIds) %(Parent.obl c) %K %C [HT HK HG HB Kc HP]
    · iframe HT HK HG HB Kc HP
      ipureintro
      exact fun _ h => h
    iintro %rv ⟨HT, -, HK, HG, Kc⟩
    imod Obl.discharge_leaf ⊤ (.thread i) {c} c (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
      $$ HK [Kc] Ac with ⟨HK, #Dc⟩
    · iapply Par.kids_congr _ $$ Kc
      intro z
      simp
    imod Th.carriers_erase_discharged ⊤ i {c} c $$ HG Dc with HG
    imodintro
    iapply HΦ
    iframe HT Hlc
    isplitl [HK]
    · iapply Par.kids_congr _ $$ HK
      intro z
      simp
    · iapply Th.carriers_congr _ $$ HG
      intro z
      simp
  · iexfalso
    iapply ghostVar_half_whole_false $$ [Gv Gv₀]
    iframe

end Specs

end Lantana.HeapLang.Examples.Handoff.Budgeted

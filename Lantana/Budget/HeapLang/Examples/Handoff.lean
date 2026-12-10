/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Handoff
public import Lantana.Budget.HeapLang.ProofMode

/-! # A handoff cell, with units

The handoff of `Lantana.HeapLang.Examples.Handoff` at a layer `ℓ`, for tasks of a depth `d`: a
task asks a unit of the depth `d` at a layer below `ℓ` (`taskAt`, `isTask`, over the invariants
below the task rank `rt`, registering below it, as in the plain file), and the receiver's inboxes and the containers of
the tasks are obligations of the layer `ℓ` created with one unit of fuel.  The invariant and its
resources are restated with this fuel; `receive` has the depth above `d`.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Handoff.Budgeted

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `send`: it calls nothing. -/
abbrev sendDepth : Depth := Depth.above []

/-- The depth of `receive`, which runs a task of the depth `d`. -/
abbrev receiveDepth (d : Depth) : Depth := Depth.above [d]

/-! ## The invariant -/

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [FairChoices Idx] (rt : GF.I)

/-- A task `f a` that discharges the obligations `K`, children of some parent `p`: it runs over
the invariants below `rt` with the node and the bill `G` of a thread and a unit of the depth `d`
at the layer `Lt` for each obligation of the bill, and gives the node and the bill back. -/
def taskAt (Lt : Layer) (d : Depth) (P : IProp GF) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(□ ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
        Budget.unit G Lt d ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗ P -∗
      lwpCutReg rt .NotStuck i ⊤ hl(v(&f) v(&a)) fun (rv : Val) => iprop(threadExpr i C hl(&rv) ∗
        thKids i G ∗ thCarriers i G ∗ Par.kids p (K' \ K)))

instance taskAt_hasRank (Lt : Layer) (d : Depth) (P : IPropAt GF rt) (f a : Val) (K : OblIds) :
    HasRank (taskAt rt Lt d P.1 f a K) rt := by
  unfold taskAt; infer_instance

instance taskAt_persistent (Lt : Layer) (d : Depth) (P : IProp GF) (f a : Val) (K : OblIds) :
    Persistent (taskAt rt Lt d P f a K) := by
  unfold taskAt; infer_instance

/-- A task of the depth `d` below the layer `ℓ`: its funds are at a layer `Lt < ℓ`, and it needs
the resource `P`. -/
def isTask (ℓ : Layer) (d : Depth) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ (Lt : Layer) (P : IPropAt GF rt), ⌜Lt < ℓ⌝ ∧ (P.1 ∗ taskAt rt Lt d P.1 f a K))

instance isTask_hasRank (ℓ : Layer) (d : Depth) (f a : Val) (K : OblIds) :
    HasRank (isTask rt ℓ d f a K) rt := by
  unfold isTask; infer_instance

/-- A task sent to the inbox `g`: it waits in a container `c` below the inbox, which holds the
task's obligations and one unit of fuel at the layer `ℓ`, above the task's funds. -/
def handoffTask (g : OblId) (ℓ : Layer) (d : Depth) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ (c : OblId) (Lt : Layer) (P : IPropAt GF rt),
    oblKids g {c} ∗ oblKids c K ∗ Obl.assigned c 1 ∗ Obl.fuel c ℓ 1 ∗ ⌜Lt < ℓ⌝ ∗ P.1 ∗
      taskAt rt Lt d P.1 f a K)

instance handoffTask_hasRank (g : OblId) (ℓ : Layer) (d : Depth) (f a : Val) (K : OblIds) :
    HasRank (handoffTask rt g ℓ d f a K) rt := by
  unfold handoffTask; infer_instance

/-- The cell is empty (and the receiver's inbox `g`, of the layer `ℓ`, has no children), or it
holds a task sent to the inbox, or a task the receiver has taken. -/
def handoffInv (b : Loc) (γd : GName) (ℓ : Layer) (d : Depth) : IProp GF :=
  iprop(∃ g : OblId,
    (b ↦{.own (1 : Qp).half} some vNone ∗ (γd ↪VAR{.own (1 : Qp).half} g) ∗ oblKids g ∅ ∗
      Wit.layer g ℓ) ∨
    (∃ (f a : Val) (K : OblIds), b ↦ some (vSome f a) ∗ (γd ↪VAR{.own (1 : Qp).half} g) ∗
      handoffTask rt g ℓ d f a K) ∨
    (∃ f a : Val, b ↦ some (vSome f a) ∗ (γd ↪VAR g)))

instance handoffInv_hasRank (b : Loc) (γd : GName) (ℓ : Layer) (d : Depth) :
    HasRank (handoffInv rt b γd ℓ d) rt := by
  unfold handoffInv; infer_instance

/-- The handoff `b` (persistent). -/
def isHandoff (b : Loc) (γ : HandoffName) (ℓ : Layer) (d : Depth) : IProp GF :=
  alwaysI alwaysN (handoffInv rt b γ.γd ℓ d)

instance isHandoff_hasRank (b : Loc) (γ : HandoffName) (ℓ : Layer) (d : Depth) :
    HasRank (isHandoff rt b γ ℓ d) (Rank.succ rt) := by
  unfold isHandoff; infer_instance

instance isHandoff_persistent (b : Loc) (γ : HandoffName) (ℓ : Layer) (d : Depth) :
    Persistent (isHandoff rt b γ ℓ d) := by
  unfold isHandoff; infer_instance

theorem guar_handoffInv (b : Loc) (γd : GName) (ℓ : Layer) (d : Depth) :
    ⊢@{IProp GF} handoffInv rt b γd ℓ d ⊨ₜ handoffInvTrSpec b := by
  unfold handoffInv handoffInvTrSpec
  set_option synthInstance.maxSize 1024 in exact (intoGuar_exists_ghost _ _).into_guar

/-- The invariant's guarantee as an instance. -/
instance guarOf_handoffInv (b : Loc) (γd : GName) (ℓ : Layer) (d : Depth) :
    GuarOf (handoffInv rt b γd ℓ d) (handoffInvTrSpec b) :=
  ⟨guar_handoffInv rt b γd ℓ d⟩

theorem guar_isHandoff (b : Loc) (γ : HandoffName) (ℓ : Layer) (d : Depth) :
    ⊢@{IProp GF} isHandoff rt b γ ℓ d ⊨ₜ □ₜ handoffInvTrSpec b := by
  unfold isHandoff
  exact (intoGuar_alwaysI _).into_guar

/-- The handoff's guarantee as an instance, for the inference (and checking) of the guarantees
of formulas containing `isHandoff`. -/
instance guarOf_isHandoff (b : Loc) (γ : HandoffName) (ℓ : Layer) (d : Depth) :
    GuarOf (isHandoff rt b γ ℓ d) (□ₜ handoffInvTrSpec b) :=
  ⟨guar_isHandoff rt b γ ℓ d⟩

/-- A handoff exists: its cell is trace-visible, its ghost name, layer and depth are not. -/
theorem guar_exists_isHandoff :
    ⊢@{IProp GF} iprop(∃ (b : Loc) (γ : HandoffName) (ℓ : Layer) (d : Depth),
      isHandoff rt b γ ℓ d) ⊨ₜ (∃ₜ b : Loc, □ₜ handoffInvTrSpec b) := by
  iapply guar_exists
  iintro %b
  iapply guar_exists_ghost
  iintro %γ
  iapply guar_exists_ghost
  iintro %ℓ
  iapply guar_exists_ghost
  iintro %d
  iapply guar_isHandoff

/-- The invariant is registered with the inbox `g`, an obligation of the layer `ℓ` without
children. -/
theorem isHandoff_initialize [InvDomain GF] [FullDomain GF] (E : CoPset) (b : Loc) (ℓ : Layer)
    (d : Depth) (g : OblId) :
    b ↦{.own (1 : Qp).half} some vNone ⊢ oblKids g ∅ -∗ Wit.layer g ℓ -∗
      |={E}=>m ∃ γ : HandoffName, isHandoff rt b γ ℓ d ∗
        (γ.γd ↪VAR{.own (1 : Qp).half} g) := by
  iintro Hb Kg #Wg
  imod ghost_var_alloc (G := GF.G) g with ⟨%γ, Gv⟩
  icases ghostVar_halves γ g $$ Gv with ⟨Gv, Gv0⟩
  imod alwaysI_alloc (E := E) (N := alwaysN) (P := handoffInv rt b γ ℓ d) $$ [Hb Kg Gv]
    with #HA
  · unfold handoffInv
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
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [HandoffG GF] [FairChoices Idx] [FullDomain GF] (rt : GF.I)

/-- Sending a task: its obligations `K` move from their parent `p` into a container below the
receiver's inbox, with their seed at a layer `ℓK` above the container's. -/
theorem send_spec (L : Layer) (i : ThreadId) (b : Loc) (f a : Val) (G : OblIds)
    (p : Parent) (K K' : OblIds) (γ : HandoffName) (ℓ : Layer) (d : Depth) (ℓK : Layer)
    (h : ℓ < ℓK) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&send) #b v(&f) v(&a)) ∗ thCarriers i G ∗
          Budget.unit G L sendDepth ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗
          Budget.seed K ℓK ∗ b ↦{.own (1 : Qp).half} some vNone ∗
          isTask rt ℓ d f a K ∗ isHandoff rt b γ ℓ d }}}
        hl(v(&send) #b v(&f) v(&a)) @ i
      l{{{ RET vUnit; threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K' \ K) }}} := by
  unfold Budget.seed
  iintro %Φ !> ⟨HT, HG, HB, HK, %hK, HFK, Hb, Htask, #Hh⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold send
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_fuel HF1
  unfold isHandoff
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := handoffInv rt b γ.γd ℓ d)
    (fun _ _ => CoPset.mem_full) $$ Hh
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  unfold handoffInv
  icases Hinv with ⟨%g, (⟨Hb0, Gv, Kg, #Wg⟩ | ⟨%f', %a', %K'', Hb0, -⟩ | ⟨%f', %a', Hb0, -⟩)⟩
  · icombine Hb Hb0 as Hb
    iapply lwp_store (C := C) (G := G) (R := ∅) $$ [HT HG HF1 Hb]
    · iframe HT Hb
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Hb⟩
    unfold isTask
    icases Htask with ⟨%Lt, %P, %hLt, HP, #Task⟩
    imod Obl.new (⊤ \ ↑alwaysN) (.obl g) ∅ ∅ ℓ 1 $$ [] Kg [] with
      ⟨%c, -, Kg, -, Kc, Ac, Fc, #Wc⟩
    · iapply Par.le_obl (ℓq := ℓ) g (Ordinals.Ordinal.le_refl _) $$ Wg
    · iempintro
    imod Obl.move_obl_set (⊤ \ ↑alwaysN) p c K' ∅ K ℓ hK $$ Wc HK Kc [HFK] with
      ⟨-, HK, Kc⟩
    · iapply BigSepS.bigSepS_impl $$ HFK
      imodintro
      iintro %k %_ Hk
      iexists ℓK
      iframe Hk
      ipureintro
      exact h
    imod Hclose $$ [Hb Gv Kg Kc Ac Fc HP]
    · unfold vSome
      iexists g
      iright
      ileft
      iexists f, a, K
      iframe Hb Gv
      unfold handoffTask
      iexists c, Lt, P
      iframe Ac Fc HP
      isplitl [Kg]
      · iapply Par.kids_congr _ $$ Kg
        intro z
        simp
      isplitl [Kc]
      · iapply Par.kids_congr _ $$ Kc
        intro z
        simp
      isplitr
      · ipureintro
        exact hLt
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

/-- Receiving, with funds below the layer of the inboxes: the receiver spins on the cell with the
gas of its inbox `g`, which it renews at every pass, and runs a sent task with the gas of the
task's container. -/
theorem receive_spec (L : Layer) (i : ThreadId) (b : Loc) (g : OblId)
    (γ : HandoffName) (ℓ : Layer) (d : Depth) (h : L < ℓ) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&receive) #b) ∗ thKids i {g} ∗ thCarriers i {g} ∗
          Budget.unit {g} L (receiveDepth d) ∗ Obl.assigned g 1 ∗
          (γ.γd ↪VAR{.own (1 : Qp).half} g) ∗ isHandoff rt b γ ℓ d }}}
        hl(v(&receive) #b) @ i
      l{{{ (r : Val), RET r; threadExpr i C hl(&r) ∗ thKids i ∅ ∗
        thCarriers i ∅ }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, Ag, Gv, #Hh⟩ HΦ
  lwp_coind as IH generalizing %g
  imod Budget.enter $$ HB with HGas
  unfold receive
  gas_step
  lwp_expr_simp
  lwp_bind hl(!#b) HT
  gas_fuel HF1
  unfold isHandoff
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := handoffInv rt b γ.γd ℓ d)
    (fun _ _ => CoPset.mem_full) $$ Hh
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  unfold handoffInv
  icases Hinv with
    ⟨%g₀, (⟨Hb, Gv₀, Kg, #Wg⟩ | ⟨%f, %a, %K, Hb, Gv₀, Htask⟩ | ⟨%f, %a, Hb, Gv₀⟩)⟩
  · iapply lwp_load (C := _ ++ C) (G := {g}) (R := ∅) $$ [HT HG HF1 Hb]
    · iframe HT Hb
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Hb⟩
    ihave %hg := ghost_var_agree _ _ _ _ _ $$ Gv Gv₀
    subst g₀
    imod Obl.discharge_leaf (⊤ \ ↑alwaysN) (.thread i) {g} g
      (Iris.Std.LawfulSet.mem_singleton.mpr rfl) $$ HK Kg Ag with ⟨HK, #Dg⟩
    imod Th.carriers_erase_discharged (⊤ \ ↑alwaysN) i {g} g $$ HG Dg with HG
    imod Obl.new (⊤ \ ↑alwaysN) (.thread i) _ _ ℓ 1 $$ [] HK HG with
      ⟨%g', -, HK, HG, Kg', Ag', Fg', #Wg'⟩
    · iapply Par.le_thread
    imod ghost_var_update_halves g' γ.γd g g $$ Gv Gv₀ with ⟨Gv, Gv₀⟩
    imod Hclose $$ [Hb Gv₀ Kg']
    · iexists g'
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
    imod Budget.gas_adopt h g' (receiveDepth d) ℵ $$ Fg' with HGas
    unfold vNone
    gas_step
    gas_step
    lwp_expr_simp
    gas_step
    lwp_expr_simp
    gas_unit HB
    iapply IH $$ %g' HT HK HG HB Ag' Gv HΦ
  · unfold handoffTask
    icases Htask with ⟨%c, %Lt, %P, Kg, Kc, Ac, Fc, %hLt, HP, #Task⟩
    iapply lwp_load (C := _ ++ C) (G := {g}) (R := ∅) $$ [HT HG HF1 Hb]
    · iframe HT Hb
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Hb⟩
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
    · iexists g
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
    imod Budget.gas_adopt hLt c (Depth.inner [d]) ℵ $$ Fc with HGas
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
    iunfold taskAt at Task
    iapply lwp_lift_cut_reg_wand (FullDomain.cut_subset_dom rt) $$ [HT HK HG HB Kc HP]
    · iapply Task $$ %i %({c} : OblIds) %(Parent.obl c) %K %C
      iframe HT HK HG HB Kc HP
      ipureintro
      exact fun _ h => h
    iintro %rv ⟨HT, HK, HG, Kc⟩
    imod Obl.discharge_leaf ⊤ (.thread i) {c} c (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
      $$ HK [Kc] Ac with ⟨HK, #Dc⟩
    · iapply Par.kids_congr _ $$ Kc
      intro z
      simp
    imod Th.carriers_erase_discharged ⊤ i {c} c $$ HG Dc with HG
    imodintro
    iapply HΦ
    iframe HT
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

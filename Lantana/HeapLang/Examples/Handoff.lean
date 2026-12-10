/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Ghost.Lib.GhostVar
public import Lantana.ProgramLogic.Coind
public import Lantana.Trace.CutReg
public import Lantana.HeapLang.Examples.Lib

/-! # A handoff cell

`send b f a` puts a task `f a` into the cell `b`, and `receive b`
waits for a task and runs it. A task comes with the obligations `K` it discharges, and its
specification `taskAt rt ℓt μ P f a K` is a higher-order one, stored in the invariant: a judgment
over the invariants below the task rank `rt` that registers formulas below it (`lwpCutReg rt`),
with a fixed postcondition; `isTask rt ℓ f a K` hides the layer `ℓt < ℓ` of its fuel and its
resource `P : IPropAt GF rt`.

The receiver's thread owns an inbox obligation `g` (layer `0`, no children). The invariant
`handoffInv` holds the cell's state and the current inbox (a ghost variable, half of it with the
receiver): empty, or a task waiting in a container `c` below the inbox, or taken.

* `send` creates the container `c` below the inbox (`Obl.new` under an obligation, with
  `Par.le_obl`) at the task's layer `ℓt`, and moves the task's obligations `K` from their parent
  into it (`Obl.move_obl_set`, paying one unit each at the layer `ℓ > ℓt`). Measure `20`.
* `receive` is proved by coinduction over the inbox (`lwp_coind`): spinning on the empty cell is
  paid by the inbox's fuel, and the inbox is renewed at every iteration (the old one is
  discharged, a new one is created with fresh fuel, `Obl.new` below the thread), so each inbox
  sees finitely many steps; with a task, the container moves up to the thread (`Obl.move_up`),
  the inbox is discharged, and the task runs with the container's fuel (`taskAt`, lifted to the
  full domain by `lwp_lift_cut_reg_wand`), after which the container is discharged. Measure `10` (a
  task brings its own fuel). The handoff has rank `succ rt`.

The guarantee `guar_isHandoff`: always, the cell holds `NONE` or a task (`handoffTr`, through
`handoffInvTrSpec_handoffTr`); the location's value is trace-visible (an existential over `Val`),
the inbox and the obligations are ghost.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Handoff

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- `λ b f a, b ← some (f, a)`. -/
def send : Val := hl_val(λ b f a, b ← some((f, a)))

/-- `rec loop b := match !b with none => loop b | some x => (fst x) (snd x)`. -/
def receive : Val :=
  hl_val(rec loop b := match !b with | none() => loop b | some(x) => (fst(x)) (snd(x)))

/-- The empty cell. -/
def vNone : Val := hl_val(none())

/-- The cell holding the task `f a`. -/
def vSome (f a : Val) : Val := hl_val(some((&f, &a)))

/-- The unit value. -/
def vUnit : Val := hl_val(#())

/-- The namespaces of the handoff and of its invariant. -/
def handoffN : Namespace := nroot.@"handoff"
def alwaysN : Namespace := handoffN.@"always"

/-! ## Ghost state -/

/-- The camera of the handoff: a ghost variable holding the receiver's current inbox. -/
class HandoffG (GF : WorldSig) where
  [ghostVar : GhostVarG GF.G OblId]

attribute [reducible, instance] HandoffG.ghostVar

/-- The ghost name of a handoff. -/
structure HandoffName where
  /-- The ghost variable of the inbox. -/
  γd : GName

/-! ## Halves of the ghost variable -/

section GhostVar
variable {GF : WorldSig} [HandoffG GF]

/-- A ghost variable is two halves. -/
theorem ghostVar_halves (γ : GName) (a : OblId) :
    (γ ↪VAR a) ⊢@{IProp GF} (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) := by
  have h := ghost_var_split (I := GF.I) (U := GF.U) (G := GF.G) γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  iintro H
  iapply h $$ H

/-- Two halves of a ghost variable agree, and make the whole. -/
theorem ghostVar_combine_halves (γ : GName) (a b : OblId) :
    (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} b) ⊢@{IProp GF}
      (γ ↪VAR a) ∗ ⌜a = b⌝ := by
  iintro ⟨H1, H2⟩
  ihave %h := ghost_var_agree γ a _ b _ $$ H1 H2
  subst h
  icombine H1 H2 as H
  iframe H
  ipureintro
  rfl

/-- A half and a whole of a ghost variable are incompatible. -/
theorem ghostVar_half_whole_false (γ : GName) (a b : OblId) :
    (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR b) ⊢@{IProp GF} False := by
  iintro ⟨H1, H2⟩
  ihave %⟨h, -⟩ := ghost_var_valid_2 γ a _ b _ $$ H1 H2
  have := DFrac.valid_op_own h
  simp at this

end GhostVar

/-! ## The invariant -/

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [FairChoices Idx] (rt : GF.I)

/-- A task `f a` that discharges `K`, run over the invariants below `rt` with the node and bill `G`
of its thread, which it gives back. -/
def taskAt (ℓt : Layer) (μ : Measure) (P : IProp GF) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(□ ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗ P -∗
      lwpCutReg rt .NotStuck i ⊤ hl(v(&f) v(&a)) fun (rv : Val) => iprop(threadExpr i C hl(&rv) ∗
        thKids i G ∗ thCarriers i G ∗ Par.kids p (K' \ K)))

instance taskAt_hasRank (ℓt : Layer) (μ : Measure) (P : IPropAt GF rt) (f a : Val)
    (K : OblIds) : HasRank (taskAt rt ℓt μ P.1 f a K) rt := by
  unfold taskAt; infer_instance

instance taskAt_persistent (ℓt : Layer) (μ : Measure) (P : IProp GF) (f a : Val) (K : OblIds) :
    Persistent (taskAt rt ℓt μ P f a K) := by
  unfold taskAt; infer_instance

/-- A task below the layer `ℓ`: its fuel is at a layer `ℓt < ℓ`, and it needs the resource
`P`. -/
def isTask (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ (ℓt : Layer) (P : IPropAt GF rt), ⌜ℓt < ℓ⌝ ∧
    (P.1 ∗ ∃ μ : Measure, taskAt rt ℓt μ P.1 f a K))

instance isTask_hasRank (ℓ : Layer) (f a : Val) (K : OblIds) :
    HasRank (isTask rt ℓ f a K) rt := by
  unfold isTask; infer_instance

/-- The receiver `g`'s inbox. A sent task waits in a container `c` below the inbox, at the
layer `ℓt` of the task's fuel; `c` holds the task's obligations and the fuel of the receiver for
running it. -/
def handoffTask (g : OblId) (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ (c : OblId) (ℓt : Layer) (μ : Measure) (P : IPropAt GF rt),
    oblKids g {c} ∗ oblKids c K ∗ Obl.assigned c 1 ∗ Obl.fuel c ℓt (μ + 10) ∗ ⌜ℓt < ℓ⌝ ∗ P.1 ∗
      taskAt rt ℓt μ P.1 f a K)

instance handoffTask_hasRank (g : OblId) (ℓ : Layer) (f a : Val) (K : OblIds) :
    HasRank (handoffTask rt g ℓ f a K) rt := by
  unfold handoffTask; infer_instance

/-- The cell is empty (and the receiver's inbox `g` has no children), or it holds a task sent
to the inbox, or a task the receiver has taken. -/
def handoffInv (b : Loc) (γd : GName) (ℓ : Layer) : IProp GF :=
  iprop(∃ g : OblId,
    (b ↦{.own (1 : Qp).half} some vNone ∗ (γd ↪VAR{.own (1 : Qp).half} g) ∗ oblKids g ∅ ∗
      Wit.layer g 0) ∨
    (∃ (f a : Val) (K : OblIds), b ↦ some (vSome f a) ∗ (γd ↪VAR{.own (1 : Qp).half} g) ∗
      handoffTask rt g ℓ f a K) ∨
    (∃ f a : Val, b ↦ some (vSome f a) ∗ (γd ↪VAR g)))

instance handoffInv_hasRank (b : Loc) (γd : GName) (ℓ : Layer) :
    HasRank (handoffInv rt b γd ℓ) rt := by
  unfold handoffInv; infer_instance

/-- The handoff `b` (persistent). -/
def isHandoff (b : Loc) (γ : HandoffName) (ℓ : Layer) : IProp GF :=
  alwaysI alwaysN (handoffInv rt b γ.γd ℓ)

instance isHandoff_hasRank (b : Loc) (γ : HandoffName) (ℓ : Layer) :
    HasRank (isHandoff rt b γ ℓ) (Rank.succ rt) := by
  unfold isHandoff; infer_instance

instance isHandoff_persistent (b : Loc) (γ : HandoffName) (ℓ : Layer) :
    Persistent (isHandoff rt b γ ℓ) := by
  unfold isHandoff; infer_instance

/-- What the handoff exports: the cell always holds `NONE` or a task `SOME (f, a)`; the task's
resources and the obligations have no trace content. -/
def handoffInvTrSpec (b : Loc) : TrProp (EventCfg Exp State Empty) :=
  (TrProp.state (PointsToSat b (.own (1 : Qp).half) vNone) ∧ₜ ⌜True⌝ₜ) ∨ₜ
    (∃ₜ (f : Val) (a : Val), TrProp.state (PointsToSat b (.own 1) (vSome f a)) ∧ₜ
      ⌜True⌝ₜ) ∨ₜ
    (∃ₜ (f : Val) (a : Val), TrProp.state (PointsToSat b (.own 1) (vSome f a)) ∧ₜ
      ⌜True⌝ₜ)

theorem guar_handoffInv (b : Loc) (γd : GName) (ℓ : Layer) :
    ⊢@{IProp GF} handoffInv rt b γd ℓ ⊨ₜ handoffInvTrSpec b := by
  unfold handoffInv handoffInvTrSpec
  set_option synthInstance.maxSize 1024 in exact (intoGuar_exists_ghost _ _).into_guar

/-- The invariant's guarantee as an instance. -/
instance guarOf_handoffInv (b : Loc) (γd : GName) (ℓ : Layer) :
    GuarOf (handoffInv rt b γd ℓ) (handoffInvTrSpec b) :=
  ⟨guar_handoffInv rt b γd ℓ⟩

theorem guar_isHandoff (b : Loc) (γ : HandoffName) (ℓ : Layer) :
    ⊢@{IProp GF} isHandoff rt b γ ℓ ⊨ₜ □ₜ handoffInvTrSpec b := by
  unfold isHandoff
  exact (intoGuar_alwaysI _).into_guar

/-- The handoff's guarantee as an instance, for the inference (and checking) of the guarantees
of formulas containing `isHandoff`. -/
instance guarOf_isHandoff (b : Loc) (γ : HandoffName) (ℓ : Layer) :
    GuarOf (isHandoff rt b γ ℓ) (□ₜ handoffInvTrSpec b) :=
  ⟨guar_isHandoff rt b γ ℓ⟩

/-- A handoff exists: its cell is trace-visible, its ghost name and layer are not. -/
theorem guar_exists_isHandoff :
    ⊢@{IProp GF} iprop(∃ (b : Loc) (γ : HandoffName) (ℓ : Layer), isHandoff rt b γ ℓ) ⊨ₜ
      (∃ₜ b : Loc, □ₜ handoffInvTrSpec b) := by
  iapply guar_exists
  iintro %b
  iapply guar_exists_ghost
  iintro %γ
  iapply guar_exists_ghost
  iintro %ℓ
  iapply guar_isHandoff

/-- The invariant is registered: a model update. The inbox `g` is an obligation at layer `0`
without children. -/
theorem isHandoff_initialize [InvDomain GF] [FullDomain GF] (E : CoPset) (b : Loc) (ℓ : Layer)
    (g : OblId) :
    b ↦{.own (1 : Qp).half} some vNone ⊢ oblKids g ∅ -∗ Wit.layer g 0 -∗
      |={E}=>m ∃ γ : HandoffName, isHandoff rt b γ ℓ ∗
        (γ.γd ↪VAR{.own (1 : Qp).half} g) := by
  iintro Hb Kg #Wg
  imod ghost_var_alloc (G := GF.G) g with ⟨%γ, Gv⟩
  icases ghostVar_halves γ g $$ Gv with ⟨Gv, Gv0⟩
  imod alwaysI_alloc (E := E) (N := alwaysN) (P := handoffInv rt b γ ℓ) $$ [Hb Kg Gv] with #HA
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

/-- Sending a task: its obligations `K` move from their parent `p` into a new container below
the receiver's inbox, each paying one unit of fuel at the layer `ℓ` above the task's. -/
theorem send_spec : ∃ μ : Measure, ∀ (i : ThreadId) (b : Loc) (f a : Val) (G : OblIds)
    (p : Parent) (K K' : OblIds) (γ : HandoffName) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&send) #b v(&f) v(&a)) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗
          ([∗set] k ∈ K, Obl.fuel k ℓ 1) ∗ b ↦{.own (1 : Qp).half} some vNone ∗
          isTask rt ℓ f a K ∗ isHandoff rt b γ ℓ }}}
        hl(v(&send) #b v(&f) v(&a)) @ i
      l{{{ RET vUnit; threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K' \ K) }}} := by
  refine ⟨20, fun i b f a G p K K' γ ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, HK, %hK, HFK, Hb, Htask, #Hh⟩ HΦ
  ihave HF := Obl.fuels_init G 20 0 $$ HF
  unfold send
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  icases Obl.fuels_add 1 12 G $$ HF with ⟨HF1, -⟩
  unfold isHandoff
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := handoffInv rt b γ.γd ℓ)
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
    -- The container of the task, below the inbox at the layer of the task's fuel.
    unfold isTask
    icases Htask with ⟨%ℓt, %P, %hlt, HP, %μ, #Task⟩
    imod Obl.new (⊤ \ ↑alwaysN) (.obl g) ∅ ∅ ℓt (μ + 10) $$ [] Kg [] with
      ⟨%c, -, Kg, -, Kc, Ac, Fc, #Wc⟩
    · iapply Par.le_obl (ℓq := 0) g (Ordinals.Ordinal.zero_le ℓt) $$ Wg
    · iempintro
    imod Obl.move_obl_set (⊤ \ ↑alwaysN) p c K' ∅ K ℓt hK $$ Wc HK Kc [HFK] with ⟨-, HK, Kc⟩
    · iapply BigSepS.bigSepS_impl $$ HFK
      imodintro
      iintro %k %_ Hk
      iexists ℓ
      iframe Hk
      ipureintro
      exact hlt
    imod Hclose $$ [Hb Gv Kg Kc Ac Fc HP]
    · unfold vSome
      iexists g
      iright
      ileft
      iexists f, a, K
      iframe Hb Gv
      unfold handoffTask
      iexists c, ℓt, μ, P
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
        exact hlt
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

/-- Receiving: the receiver spins on the cell with the fuel of its inbox `g`, which it renews
at every iteration; once a task has been sent, it runs it with the fuel of the task's
container. The loop is not claimed to terminate (with nothing sent it spins forever). -/
theorem receive_spec : ∃ μ : Measure, ∀ (i : ThreadId) (b : Loc) (g : OblId)
    (γ : HandoffName) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&receive) #b) ∗ thKids i {g} ∗ thCarriers i {g} ∗
          ([∗set] g' ∈ ({g} : OblIds), Obl.fuel g' 0 μ) ∗ Obl.assigned g 1 ∗
          (γ.γd ↪VAR{.own (1 : Qp).half} g) ∗ isHandoff rt b γ ℓ }}}
        hl(v(&receive) #b) @ i
      l{{{ (v : Val), RET v; threadExpr i C hl(&v) ∗ thKids i ∅ ∗
        thCarriers i ∅ }}} := by
  -- For the internal steps; a task brings its own fuel.
  refine ⟨10, fun i b g γ ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF, Ag, Gv, #Hh⟩ HΦ
  lwp_coind as IH generalizing %g
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold receive
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(!#b) HT
  icases Obl.fuels_add 1 8 _ $$ HF with ⟨HF1, HF⟩
  unfold isHandoff
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := handoffInv rt b γ.γd ℓ)
    (fun _ _ => CoPset.mem_full) $$ Hh
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  unfold handoffInv
  icases Hinv with
    ⟨%g₀, (⟨Hb, Gv₀, Kg, #Wg⟩ | ⟨%f, %a, %K, Hb, Gv₀, Htask⟩ | ⟨%f, %a, Hb, Gv₀⟩)⟩
  · -- The cell is empty: renew the inbox, and loop.
    iapply lwp_load (C := _ ++ C) (G := {g}) (R := ∅) $$ [HT HG HF1 Hb]
    · iframe HT Hb
      iapply stepPre_nil $$ HG HF1
    iintro ⟨HT, ⟨HG, -⟩, Hb⟩
    ihave %hg := ghost_var_agree _ _ _ _ _ $$ Gv Gv₀
    subst g₀
    imod Obl.discharge_leaf (⊤ \ ↑alwaysN) (.thread i) {g} g
      (Iris.Std.LawfulSet.mem_singleton.mpr rfl) $$ HK Kg Ag with ⟨HK, #Dg⟩
    imod Th.carriers_erase_discharged (⊤ \ ↑alwaysN) i {g} g $$ HG Dg with HG
    imod Obl.new (⊤ \ ↑alwaysN) (.thread i) _ _ 0 (((3 : Nat) : Measure) + 10) $$ [] HK HG with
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
    icases (Obl.fuel_add g' _ _ _).mp $$ Fg' with ⟨F3, F10⟩
    ihave F3 : Obl.fuels {g'} 3 $$ [F3]
    · unfold Obl.fuels
      iapply BigSepS.bigSepS_singleton.mpr
      iexists _
      iexact F3
    unfold vNone
    lwp_step HT HG F3
    lwp_step HT HG F3
    lwp_expr_simp
    lwp_step HT HG F3
    lwp_expr_simp
    iapply IH $$ %g' HT HK HG [F10] Ag' Gv HΦ
    iapply BigSepS.bigSepS_singleton.mpr
    iexact F10
  · -- A task: its container moves up to the thread, the inbox is discharged, and the task runs
    -- with the container's fuel.
    unfold handoffTask
    icases Htask with ⟨%c, %ℓt, %μ, %P, Kg, Kc, Ac, Fc, %hlt, HP, #Task⟩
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
    icases (Obl.fuel_add c _ _ _).mp $$ Fc with ⟨Fμ, F10⟩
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
    ihave F10 : Obl.fuels {c} 10 $$ [F10]
    · unfold Obl.fuels
      iapply BigSepS.bigSepS_singleton.mpr
      iexists _
      iexact F10
    unfold vSome
    lwp_step HT HG F10
    lwp_step HT HG F10
    lwp_step HT HG F10
    lwp_expr_simp
    lwp_step HT HG F10
    lwp_step HT HG F10
    lwp_expr_simp
    iapply lwp_mupd
    iunfold taskAt at Task
    iapply lwp_lift_cut_reg_wand (FullDomain.cut_subset_dom rt) $$ [HT HK HG Fμ Kc HP]
    · iapply Task $$ %i %({c} : OblIds) %(Parent.obl c) %K %C
      iframe HT HK HG Kc HP
      isplitl [Fμ]
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact Fμ
      · ipureintro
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

/-! ## The handoff cell, at the level of traces -/

section Traces

/-- The cell `b` holds `v` in the current state of the trace (any fraction). -/
def trCell (b : Loc) (v : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ dq : DFrac, TrProp.state (PointsToSat b dq v)

theorem trCell_intro (b : Loc) (dq : DFrac) (v : Val) :
    TrProp.state (PointsToSat b dq v) ⊆ trCell b v :=
  fun _ h => ⟨dq, h⟩

/-- At all times the cell is empty or holds a task. -/
def handoffTr (b : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (trCell b vNone ∨ₜ ∃ₜ (f : Val) (a : Val), trCell b (vSome f a))

theorem handoffInvTrSpec_handoffTr (b : Loc) : (□ₜ handoffInvTrSpec b) ⊆ handoffTr b := by
  intro τ h m hm
  rcases h m hm with ⟨h, _⟩ | ⟨f, a, h, _⟩ | ⟨f, a, h, _⟩
  · exact .inl ⟨.own (1 : Qp).half, h⟩
  · exact .inr ⟨f, a, .own 1, h⟩
  · exact .inr ⟨f, a, .own 1, h⟩

end Traces

end Lantana.HeapLang.Examples.Handoff

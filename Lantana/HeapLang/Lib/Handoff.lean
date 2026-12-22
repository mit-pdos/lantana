/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Task
public import Lantana.HeapLang.TemporalLaws
public import Lantana.Lib.GhostVar
public import NoStepIndex.ProofMode.Invariants

/-! # The hand-off cell

`send b f a` puts the task `f a` into the cell `b`, and `receive b` waits for a task and runs it.
The receiver's thread owns an inbox obligation, which the ghost variable `γ` records. The always
`isHandoff b γ ℓ` holds the cell and the inbox: the cell is empty, or it holds a task that waits
in a container below the inbox, or a task the receiver has taken. A task is stored as the code of
its runs (`Task.knownRunsCode`), read at the knowledge of the thread that opens the always.
`send` moves the task's obligations into a new container below the inbox. `receive` is proved by
coinduction: it renews the inbox on every pass, so that each inbox sees finitely many steps, and
runs a task with the fuel of its container. The guarantee: always, the cell holds `NONE` or a
task (`handoffTr`).

## Main statements
`isHandoff_initialize`, `send_spec`, `receive_spec`, `guar_isHandoff`, `guar_exists_isHandoff`,
`handoffInvTrSpec_handoffTr` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Handoff
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.Task (knownRuns knownRunsCode isTask)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The programs -/

/-- `λ b f a, b ← some (f, a)`. -/
def send : Val := hl_val(λ b f a, b ← some((f, a)))

/-- `rec loop b := match !b with none => loop b | some x => (fst x) (snd x)`. -/
def receive : Val :=
  hl_val(rec loop b := match !b with | none() => loop b | some(x) => (fst(x)) (snd(x)))

/-- The empty cell. -/
abbrev vNone : Val := hl_val(none())

/-- The cell holding the task `f a`. -/
abbrev vSome (f a : Val) : Val := hl_val(some((&f, &a)))

/-- The namespace of the hand-off. -/
abbrev handoffN : Namespace := nroot.@"handoff"

/-- The namespace of the hand-off's always. -/
abbrev alwaysN : Namespace := handoffN.@"always"

/-! ## The handle -/

section Handle
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The inbox `g` holds a sent task: it waits in a container `c` below the inbox, at the layer
`ℓt < ℓ` of the task's fuel; `c` holds the task's obligations `K` and the fuel of the receiver
for running it. -/
abbrev handoffTask (g : OblId) (ℓ : Layer) (f a : Val) (K : OblIds) : S.Code :=
  code(∃ (c : OblId) (ℓt : Layer) (μ : Measure), oblKids g {c} ∗ oblKids c K ∗
    Obl.assigned c 1 ∗ Obl.fuel c ℓt (μ + 10) ∗ ⌜ℓt < ℓ⌝ ∗ knownRunsCode ℓt μ f a K)

/-- The content of the hand-off's always: the cell is empty and the receiver's inbox `g` has no
children, or the cell holds a task sent to the inbox, or a task the receiver has taken. -/
abbrev handoffInv (b : Loc) (γ : GName) (ℓ : Layer) : S.Code :=
  code(∃ g : OblId,
    (b ↦{.own (Qp.half 1)} vNone ∗ (γ ↪VAR{.own (Qp.half 1)} g) ∗ oblKids g ∅ ∗
      Wit.layer g 0) ∨
    (∃ (f a : Val) (K : OblIds), b ↦ vSome f a ∗ (γ ↪VAR{.own (Qp.half 1)} g) ∗
      handoffTask g ℓ f a K) ∨
    (∃ f a : Val, b ↦ vSome f a ∗ (γ ↪VAR g)))

/-- The hand-off at the cell `b`, whose receiver's inbox the ghost variable `γ` records; its
tasks are below the layer `ℓ`. -/
def isHandoff (b : Loc) (γ : GName) (ℓ : Layer) : S.iProp :=
  alwaysI 0 alwaysN (handoffInv b γ ℓ)

instance isHandoff_persistent (b : Loc) (γ : GName) (ℓ : Layer) :
    Persistent (isHandoff (S := S) b γ ℓ) := by
  unfold isHandoff; infer_instance

instance isHandoff_hasCode (b : Loc) (γ : GName) (ℓ : Layer) :
    HasCode S.level (isHandoff (S := S) b γ ℓ) := by
  unfold isHandoff; infer_instance

/-- The guarantee of the content of the always, state by state: the cell holds `NONE`, or a task
`SOME (f, a)`, sent or taken; the inbox, the ghost variable and the task have no trace
content. -/
def handoffInvTrSpec (b : Loc) : TrProp (EventCfg Exp State Empty) :=
  (pointsToTr b vNone (.own (Qp.half 1)) ∧ₜ ⌜True⌝ₜ) ∨ₜ
    (∃ₜ (f : Val) (a : Val), pointsToTr b (vSome f a) ∧ₜ ⌜True⌝ₜ) ∨ₜ
    (∃ₜ (f : Val) (a : Val), pointsToTr b (vSome f a) ∧ₜ ⌜True⌝ₜ)

/-- The guarantee of the handle as an instance, for the guarantees of the formulas that hold a
hand-off: checked against the stated property, which inference does not find. -/
instance guarOfAt_isHandoff (G : S.Know) (b : Loc) (γ : GName) (ℓ : Layer) {t : Ordinal.{0}}
    [RankLe (Rank.succ 0) t] :
    GuarOfAt S.bound (S.level.dec G) t (isHandoff b γ ℓ) (□ₜ handoffInvTrSpec b) :=
  ⟨by unfold isHandoff handoffInvTrSpec; exact IntoGuarAt.into_guar⟩

theorem guar_isHandoff (b : Loc) (γ : GName) (ℓ : Layer) :
    ⊢ isHandoff (S := S) b γ ℓ ⊨ₜ[1] □ₜ handoffInvTrSpec b :=
  GuarOfAt.guar_of

/-- A hand-off exists: its cell is seen on the trace, its ghost name and its layer are not. -/
theorem guar_exists_isHandoff :
    ⊢ iprop(∃ (b : Loc) (γ : GName) (ℓ : Layer), isHandoff (S := S) b γ ℓ) ⊨ₜ[1]
      ∃ₜ b : Loc, □ₜ handoffInvTrSpec b :=
  IntoGuarAt.into_guar

/-- A hand-off is allocated from half of its empty cell and the receiver's inbox `g`, an
obligation of the witness layer `0` without children; the other half of the ghost variable,
which holds `g`, goes to the receiver. -/
theorem isHandoff_initialize {G : S.Know} {E : NSet Name} (b : Loc) (ℓ : Layer) (g : OblId) :
    b ↦{.own (Qp.half 1)} vNone ⊢ oblKids g ∅ -∗ Wit.layer g 0 -∗
      |={E}=>m[G] ∃ γ : GName, isHandoff b γ ℓ ∗ (γ ↪VAR{.own (Qp.half 1)} g) := by
  iintro Hb Kg #Wg
  imod ghostVar_alloc_halves g with ⟨%γ, Gv, Gv0⟩
  imod Level.alwaysI_alloc (G := G) (E := E) (s := 0) (N := alwaysN) (p := handoffInv b γ ℓ)
    $$ [Hb Kg Gv] with #HA
  · iexists g
    ileft
    iframe Hb Gv Kg Wg
  imodintro
  iexists γ
  unfold isHandoff
  iframe HA Gv0

end Handle

/-! ## The specifications -/

section Specs
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- Sending a task at the knowledge `G`: its obligations `K` move from their parent `p` into a new
container below the receiver's inbox, each paying one unit of fuel at the layer `ℓ` above the
task's; the steps are paid by the bill `D` of the thread with the fuel `μ` of each of its
obligations. -/
theorem send_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds) (b : Loc)
    (f a : Val) (p : Parent) (K K' : OblIds) (γ : GName) (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗
        ([∗set] k ∈ K, Obl.fuel k ℓ 1) ∗ b ↦{.own (Qp.half 1)} vNone ∗ isTask G ℓ f a K ∗
        isHandoff b γ ℓ }}
      hl(v(&send) #b v(&f) v(&a)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K' \ K) }} := by
  refine ⟨20, fun G i D b f a p K K' γ ℓ => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HP, %hK, HFK, Hb, Htask, #Hh⟩ HΦ
  ihave HF := Obl.fuels_init D 20 0 $$ HF
  unfold send
  lwp_pures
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

/-- Receiving: the receiver spins on the cell with the fuel of its inbox `g`, which it renews at
every pass; once a task has been sent, it runs it with the fuel of the task's container. The loop
is not claimed to terminate: with nothing sent it spins forever. -/
theorem receive_spec : ∃ μ : Measure, ∀ (i : ThreadId) (b : Loc) (g : OblId) (γ : GName)
    (ℓ : Layer),
    l{{ thKids i {g} ∗ thCarriers i {g} ∗ ([∗set] g' ∈ ({g} : OblIds), Obl.fuel g' 0 μ) ∗
        Obl.assigned g 1 ∗ (γ ↪VAR{.own (Qp.half 1)} g) ∗ isHandoff b γ ℓ }}
      hl(v(&receive) #b) @ i
    l{{ (v : Val), RET v; thKids i ∅ ∗ thCarriers i ∅ }} := by
  refine ⟨10, fun i b g γ ℓ => ?_⟩
  lwp_start
  iintro ⟨HK, HD, HF, Ag, Gv, #Hh⟩ HΦ
  lwp_cofix as IH generalizing %g
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold receive
  lwp_rec
  lwp_bind hl(!#b)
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
    imod Obl.new (⊤ \ ↑alwaysN) (.thread i) ∅ ∅ 0 (3 + 10) $$ [] HK HD with
      ⟨%g', -, HK, HD, Kg', Ag', Fg', #Wg'⟩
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
    icases (Obl.fuel_add g' _ _ _).1 $$ Fg' with ⟨F3, F10⟩
    ihave F3 := Obl.fuels_singleton g' _ _ $$ F3
    lwp_pures
    iapply IH $$ %g' HT HK HD [F10] Ag' Gv HΦ
    iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 0 10)).2 $$ F10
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

/-! ## The runs -/

/-- At all times the cell is empty or holds a task. -/
def handoffTr (b : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (pointsToTr b vNone ∨ₜ ∃ₜ (f : Val) (a : Val), pointsToTr b (vSome f a))

/-- The fraction of the cell is not seen on the trace. -/
theorem handoffInvTrSpec_handoffTr (b : Loc) : (□ₜ handoffInvTrSpec b) ⊆ handoffTr b := by
  intro τ h m hm
  rcases h m hm with ⟨h, _⟩ | ⟨f, a, h, _⟩ | ⟨f, a, h, _⟩
  · exact .inl h
  · exact .inr ⟨f, a, h⟩
  · exact .inr ⟨f, a, h⟩

end Lantana.HeapLang.Handoff

end

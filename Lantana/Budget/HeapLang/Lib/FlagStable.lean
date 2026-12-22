/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.FlagStable
public import Lantana.Budget.HeapLang.Lib.Flag

/-! # The stable flag, paid by units

The specifications of `Lantana.HeapLang.FlagStable` with a unit of a depth in place of fuel of a
measure. The programs are the flag's, `Flag.init`, `Flag.set` and `Flag.wait`, and so are their
depths (`Flag.Budgeted.initDepth`, `Flag.Budgeted.setBodyDepth`, `Flag.Budgeted.setDepth`,
`Flag.Budgeted.waitDepth`): a call is paid by one unit of the depth of its function for each
obligation of the bill of the thread, in fuel of any layer `L`, above the flag's for `Flag.wait`.
The obligation of a new flag carries a unit of a depth that the caller chooses, at its own layer.
The handle, the token, the guarantees and the allocation are the stable flag's.

## Main statements
`init_spec`, `init_thread_spec`, `set_body_spec`, `set_spec`, `set_known`, `wait_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.FlagStable.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (alwaysN)
open Lantana.HeapLang.Flag.Budgeted (initDepth setBodyDepth setDepth waitDepth)
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

section Specs
variable {S : Sig}

/-- `Flag.init` makes a stable flag on a new obligation `k` of the parent `p`, at the layer `ℓ`,
added to its children `K` and its bill `D'`; `k` carries a unit of the depth `d` at its layer.
The call is paid by a unit of `initDepth` for each obligation of the bill `D` of the thread. -/
theorem init_spec (L : Layer) (i : ThreadId) (D : OblIds) (ℓ : Layer) (d : Depth) (p : Parent)
    (K D' : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L initDepth ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p D' }}
      hl(v(&Flag.init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i D ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D'.insert k) ∗ oblKids k ∅ ∗ Budget.unit {k} ℓ d ∗ flagTk l k ∗
        isFlag l k ℓ }} := by
  lwp_start
  iintro ⟨HD, HB, #Hle, HK, HD'⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold Flag.init
  gas_pures
  gas_fuel HF
  lwp_alloc l with Hl
  lwp_value
  imod isFlag_init l p K D' ℓ d.unit $$ Hle Hl HK HD' with
    ⟨%k, %hk, HK, HD', Hkk, Hf, Htk, #Hflag⟩
  ihave Hf := (Budget.unit_singleton k d).2 $$ Hf
  imodintro
  iapply HΦ $$ %l %k
  iframe HT HD HK HD' Hkk Hf Htk Hflag
  ipureintro
  exact hk

/-- `Flag.init` when the new obligation is a child of the calling thread: it is added to the
thread's children `K` and to its bill `D`, which pays the call. -/
theorem init_thread_spec (L : Layer) (i : ThreadId) (D : OblIds) (ℓ : Layer) (d : Depth)
    (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L initDepth ∗ thKids i K }}
      hl(v(&Flag.init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i (D.insert k) ∗ ⌜k ∉ K⌝ ∗
        thKids i (K.insert k) ∗ oblKids k ∅ ∗ Budget.unit {k} ℓ d ∗ flagTk l k ∗
        isFlag l k ℓ }} := by
  lwp_start
  iintro ⟨HD, HB, HK⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold Flag.init
  gas_pures
  gas_fuel HF
  lwp_alloc l with Hl
  lwp_value
  imod isFlag_init l (.thread i) K D ℓ d.unit $$ [] Hl HK HD with
    ⟨%k, %hk, HK, HD, Hkk, Hf, Htk, #Hflag⟩
  · iapply Par.le_thread
  ihave Hf := (Budget.unit_singleton k d).2 $$ Hf
  imodintro
  iapply HΦ $$ %l %k
  iframe HT HD HK Hkk Hf Htk Hflag
  ipureintro
  exact hk

/-- The body of `Flag.set`, the store, at the stable flag: from the token and a child `k` of the
parent `p` with no children of its own, it stores `1`, allocates the always of the set flag and
discharges `k`; the step is paid by a unit of `setBodyDepth` for each obligation of the bill `D`
of the thread. The triple of `Flag.set` and its claim follow from it. -/
theorem set_body_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setBodyDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(#l ← #1) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  gas_fuel HF
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  iinv HA with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    unfold flagTk
    iapply Level.untilI_discharged_false $$ HU Hd
  unfold flagTk
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  imod Level.untilI_discharge (G := G) (E := ⊤ \ ↑alwaysN) $$ HU with ⟨Hl, Hdis⟩
  lwp_store
  lwp_value
  imod Level.alwaysI_alloc (G := G) (s := 0) (N := valueN) (p := code(l ↦ hl_val(#1))) $$ Hl
    with #Av
  imod Hdis $$ %p %K %hk HK Hkk Av %_ with H
  imodintro
  imod H with ⟨-, HK, #Hd⟩
  imodintro
  isplitl []
  · iright
    iframe Av
    iexact Hd
  iapply HΦ
  iframe HT HD HK Hd

/-- `Flag.set` discharges the stable flag's obligation: its first step, then its body, paid by a
unit of `setDepth` for each obligation of the bill `D` of the thread. -/
theorem set_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold Flag.set
  gas_step
  gas_unit HB : setBodyDepth
  lwp_apply set_body_spec L i D l k ℓ p K $$ [$HD $HB $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, Hd⟩
  · ipureintro
    exact hk
  iapply HΦ
  iframe HT HD HK Hd

/-- `Flag.set` may be stored bare at the stable flag: the triple claim of `set_spec`, at every
thread, is known, paid by the unit through the cost of its first step and its body
(`Budget.known_intro_pure_step_triple`). -/
theorem set_known (L : Layer) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds) :
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ Budget.unit D L setDepth ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}) := by
  unfold Flag.set
  refine Budget.known_intro_pure_step_triple (.seq (.steps 1) (.call setBodyDepth))
    ⟨trivial, by depth_lt⟩ fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HP, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HF, HB⟩
  ihave HF := Budget.paid_steps 1 $$ HF
  ihave HB := (Budget.paid_call _).1 $$ HB
  iexists D, ∅
  isplitl [HD HF]
  · iapply stepPre_nil $$ HD HF
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  lwp_apply set_body_spec L i D l k ℓ p K $$ [$HD $HB $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, Hd⟩
  · ipureintro
    exact hk
  iapply HΦ
  iframe HT HD HK Hd
  ipureintro
  rfl

/-- `Flag.wait` returns `1` with `k` discharged: the call is paid by a unit of `waitDepth` for
each obligation of the bill `D` of the thread, in fuel of a layer `L` above the flag's `ℓ`, and
`Flag.wait` terminates because the setter holds `k`: a read that sees `0` observes the witness of
`k`, whose credit pays the next pass (`Budget.gas_wait_ind`). -/
theorem wait_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (h : ℓ < L) :
    l{{ thCarriers i D ∗ Budget.unit D L waitDepth ∗ isFlag l k ℓ }}
      hl(v(&Flag.wait) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, #Hflag⟩ HΦ
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  imod Budget.enter_wait $$ HB with HW
  imod Budget.gas_wait_ind k h
    iprop(threadExpr i C hl(v(&Flag.wait) #l) -∗ thCarriers i D -∗
      (threadExpr i C (ofVal hl_val(#1)) ∗ (thCarriers i D ∗ Obl.discharged k) -∗
        Φ hl_val(#1)) -∗
      LWP hl(v(&Flag.wait) #l) @ G ; i ; ⊤ {{ Φ }}) $$ HW Wk [] with HP
  · iintro !> IH
    imodintro
    iintro HGas HT HD HΦ
    unfold Flag.wait
    gas_step
    lwp_bind hl(!#l)
    gas_fuel HF
    iinv HA with (Hinv | ⟨#Hd, #Av⟩) Hclose
    · unfold flagTk
      imod Level.untilI_acc (G := G) (E := ⊤ \ ↑alwaysN) $$ Hinv with ⟨Hl, Hucl⟩
      lwp_load $$ Wk with HW
      lwp_value
      imodintro
      imod Hucl $$ Hl with Hu
      icases HW with (Hc | #Hd)
      rotate_left
      · iexfalso
        iapply Level.untilI_discharged_false $$ Hu Hd
      imodintro
      imod Hclose $$ [Hu]
      · ileft
        iexact Hu
      imodintro
      gas_pures
      imod IH $$ Hc with HP
      iapply HP $$ HT HD HΦ
    · iinv Av with Hl Hvclose
      lwp_load
      lwp_value
      imodintro
      imod Hvclose $$ Hl
      imodintro
      imod Hclose $$ []
      · iright
        iframe Av Hd
      imodintro
      gas_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT HD Hd
  iapply HP $$ HT HD HΦ

end Specs

end Lantana.HeapLang.FlagStable.Budgeted

end

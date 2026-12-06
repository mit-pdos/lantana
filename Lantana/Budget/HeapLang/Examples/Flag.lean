/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Flag
public import Lantana.Budget.HeapLang.ProofMode

/-! # The flag, with units

The specifications of `Lantana.HeapLang.Examples.Flag` with `Budget.unit` in place of a measure:
`init`, `set` and `wait` each have a depth, and hold with funds of every layer (`wait`: of the
layers above the flag's obligation).  A new flag carries one unit of fuel at its layer.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Flag.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `init`: it calls nothing. -/
abbrev initDepth : Depth := Depth.above []

/-- The depth of `set`: it calls nothing. -/
abbrev setDepth : Depth := Depth.above []

/-- The depth of `wait`: it calls nothing. -/
abbrev waitDepth : Depth := Depth.above []

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

theorem init_spec (L : Layer) (lc : Fuel) (i : ThreadId) (G : OblIds) (p : Parent)
    (K B : OblIds) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p B }}}
        hl(v(&init) #()) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#x); threadExpr i C hl(#x) ∗ £ₒ lc ∗
        thCarriers i G ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ 1 ∗
        flagTk x k ∗ isFlag x k ℓ }}} := by
  iintro %Φ !> ⟨HT, HG, HB, #Hle, HK, Hb⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_step with Hlc : lc
  lwp_expr_simp
  iapply lwp_mupd
  gas_fuel HF
  iapply lwp_alloc (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF]
  · iframe HT
    iapply stepPre_nil $$ HG HF
  iintro %x ⟨HT, ⟨-, HG, -⟩, Hx, -⟩
  rw [show (hl_val(#0) : Val) = v0 from rfl]
  imod isFlag_init ⊤ x p K B ℓ 1 $$ Hle Hx HK Hb with ⟨%k, %hk, HK, Hb, Hkk, Hf, Htk, #Hflag⟩
  imodintro
  iapply HΦ $$ %x %k
  iframe
  isplitl
  · ipureintro
    exact hk
  · iexact Hflag

theorem set_spec (L : Layer) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
          Budget.unit G L setDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HG, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold isFlag set
  icases Hflag with ⟨#Wk, #HA⟩
  gas_step with Hlc : lc +ₕ 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
  gas_fuel HF
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
    (fun _ _ => CoPset.mem_full) $$ HA
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  iapply lwp_credit_later $$ Hc1
  inext
  unfold flagInv flagTk
  icases Hinv with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ HU Hd
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  ihave HU := untilI_discharge (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU
  iapply lwp_credit_later $$ Hc2
  inext
  icases HU with ⟨Hl, Hdis⟩
  iapply lwp_store (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  imod Hdis $$ %p %K %hk HK Hkk Hl %_ with H
  imod H with ⟨Hl, HK, #Hd⟩
  imodintro
  imod Hclose $$ [Hl]
  · inext
    iright
    iframe Hl
    iexact Hd
  imodintro
  iapply HΦ
  iframe
  iexact Hd

/-- The same operations when the flag's obligation is a child of the calling thread itself. -/
theorem init_thread_spec (L : Layer) (lc : Fuel) (i : ThreadId) (G : OblIds) (ℓ : Layer)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&init) #()) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#x); threadExpr i C hl(#x) ∗ £ₒ lc ∗
        ⌜k ∉ G⌝ ∗ thKids i (G.insert k) ∗ thCarriers i (G.insert k) ∗ oblKids k ∅ ∗
        Obl.fuel k ℓ 1 ∗ flagTk x k ∗ isFlag x k ℓ }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_step with Hlc : lc
  lwp_expr_simp
  iapply lwp_mupd
  gas_fuel HF
  iapply lwp_alloc (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF]
  · iframe HT
    iapply stepPre_nil $$ HG HF
  iintro %x ⟨HT, ⟨-, HG, -⟩, Hx, -⟩
  rw [show (hl_val(#0) : Val) = v0 from rfl]
  imod isFlag_init ⊤ x (.thread i) G G ℓ 1 $$ [] Hx HK HG with
    ⟨%k, %hk, HK, HG, Hkk, Hf, Htk, #Hflag⟩
  · iapply Par.le_thread
  imodintro
  iapply HΦ $$ %x %k
  iframe
  isplitl
  · ipureintro
    exact hk
  · iexact Hflag

theorem set_thread_spec (L : Layer) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L setDepth ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold isFlag set
  icases Hflag with ⟨#Wk, #HA⟩
  gas_step with Hlc : lc +ₕ 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
  gas_fuel HF
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
    (fun _ _ => CoPset.mem_full) $$ HA
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  iapply lwp_credit_later $$ Hc1
  inext
  unfold flagInv flagTk
  icases Hinv with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ HU Hd
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  ihave HU := untilI_discharge (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU
  iapply lwp_credit_later $$ Hc2
  inext
  icases HU with ⟨Hl, Hdis⟩
  iapply lwp_store (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  imod Hdis $$ %(.thread i) %G %hk HK Hkk Hl %_ with H
  imod H with ⟨Hl, HK, #Hd⟩
  imod Th.carriers_erase_discharged _ i G k $$ HG Hd with HG
  imodintro
  imod Hclose $$ [Hl]
  · inext
    iright
    iframe Hl
    iexact Hd
  imodintro
  iapply HΦ
  iframe
  iexact Hd

/-- Waiting is fair at the layers whose funds are above the flag's witness layer. -/
theorem wait_spec (L : Layer) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
    (ℓ : Layer) (h : ℓ < L) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
          Budget.unit G L waitDepth ∗ isFlag l k ℓ }}}
        hl(v(&wait) #l) @ i
      l{{{ RET v1; threadExpr i C hl(#1) ∗ £ₒ lc ∗ thCarriers i G ∗
        Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HG, HB, #Hflag⟩ HΦ
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  imod Budget.enter_wait $$ HB with HW
  imod Budget.gas_wait_ind k h
    iprop(threadExpr i C hl(v(&wait) #l) -∗ thCarriers i G -∗
      (threadExpr i C hl(#1) ∗ £ₒ lc ∗ thCarriers i G ∗ Obl.discharged k -∗ Φ v1) -∗
      lWP hl(v(&wait) #l) @ i {{ Φ }}) $$ HW Wk [] with HP
  · imodintro
    iintro IH
    imodintro
    iintro HGas HT HG HΦ
    unfold wait
    gas_step with Hc : 1 +ₕ 1
    icases tlc_split.mp $$ Hc with ⟨Hc1, Hc2⟩
    lwp_expr_simp
    lwp_bind hl(!#l)
    gas_fuel HF1
    ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
      (fun _ _ => CoPset.mem_full) $$ HA
    ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
    imod Hacc with ⟨Hinv, Hclose⟩
    iapply lwp_credit_later $$ Hc1
    inext
    unfold flagInv
    icases Hinv with (Hinv | ⟨#Hd, Hl⟩)
    · ihave Hu := untilI_acc (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ Hinv
      ihave Hu := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hu
      imod Hu
      iapply lwp_credit_later $$ Hc2
      inext
      icases Hu with ⟨Hl, Hucl⟩
      iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := {k}) $$ [HT HG HF1 Hl]
      · iframe HT Hl
        iapply stepPre_wit $$ HG HF1 Wk
      iintro ⟨HT, ⟨-, HG, HW⟩, Hl⟩
      icases Wit.creds_singleton k $$ HW with (Hwc | #Hd)
      rotate_left
      · imod Hucl $$ [Hl] with Hu
        · inext
          iexact Hl
        iexfalso
        iapply untilI_discharged_false $$ Hu Hd
      imod Hucl $$ [Hl] with Hu
      · inext
        iexact Hl
      imodintro
      imod Hclose $$ [Hu]
      · inext
        ileft
        iexact Hu
      imodintro
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      gas_step
      gas_step
      gas_step
      imod IH $$ Hwc with HP
      iapply HP $$ HT HG HΦ
    · iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hl]
      · iframe HT Hl
        iapply stepPre_nil $$ HG HF1
      iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
      imod Hclose $$ [Hl]
      · inext
        iright
        iframe Hl
        iexact Hd
      imodintro
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      gas_step
      gas_step
      gas_step with Hlc : lc
      iapply lwp_value'
      rw [show Φ hl_val(#1) = Φ v1 from rfl]
      iapply HΦ
      iframe
      iexact Hd
  iapply HP $$ HT HG HΦ

end Specs

end Lantana.HeapLang.Examples.Flag.Budgeted

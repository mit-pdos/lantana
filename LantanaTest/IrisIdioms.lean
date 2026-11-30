/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the idioms of proofs written against Iris-Lean, over Lantana's fancy update:
Iris-Lean's later credits `£ n`, invariants and cancelable invariants, with the namespaces of
such a proof opened and the names unqualified. The closed world `TestGF` is the one of
`LantanaTest.FUpd` with a slot for the tokens of cancelable invariants (slot 4).

With both namespaces open, the unqualified names `lc_fupd_elim_later`, `lc_fupd_add_later` and
`lc_fupd_add_laterN` are Iris-Lean's rules (stated with `£`), and they apply to Lantana's credits
`£ₙ n` (section `Resolution`). -/

namespace LantanaTest.IrisIdioms

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana

noncomputable def TestGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨ULiftOF (constOF CoPsetDisjL)⟩
  | 2 => ⟨ULiftOF (constOF (DisjointLeibnizSet PosSet))⟩
  | 3 => ⟨ULiftOF.{4} (CreditF Ordinals.Ordinal.{1})⟩
  | 4 => ⟨ULiftOF (constOF Qp)⟩
  | _ => ⟨constOFU Unit⟩

noncomputable instance : WsatGpreS TestGF where
  inv := ElemG.ofEq 0 (by unfold TestGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold TestGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold TestGF; rfl)

noncomputable instance : TlcGpreS TestGF where
  elem := (ElemG.ofEq 3 (by unfold TestGF; rfl)).ofLift

noncomputable instance : InvGpreS TestGF where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

/-- The world provides the camera of cancelable invariants. -/
noncomputable instance : CInvG TestGF where
  inv := ElemG.ofEqLift 4 (by unfold TestGF; rfl)

/-! Iris-Lean's credit classes resolve to Lantana's instances. -/

example [TlcGS TestGF] : (inferInstance : BILaterCredits (IProp TestGF)) = uPred_bi_lc := rfl

example [TlcGS TestGF] :
    (inferInstance : BIBUpdLaterCredits (IProp TestGF)) = uPred_bi_bupd_lc := rfl

example [InvGS TestGF] :
    (inferInstance : BIFUpdLaterCredits (IProp TestGF)) = uPred_bi_fupd_lc := rfl

/-- `£ 0` comes by a basic update. -/
example [TlcGS TestGF] : ⊢@{IProp TestGF} |==> £ 0 := lc_zero

section Credits

variable [InvGS TestGF] {N : Namespace}

/-- `£ n` is `£ₙ n`: a proof passes from one to the other in both directions. -/
example (n : Nat) : (£ n : IProp TestGF) = £ₙ n := lc_eq n

example (P : IProp TestGF) : £ 1 ∗ ▷ (|==>r P) ⊢ |==>r P := by
  rw [lc_eq]
  exact tlc_later

example : (£ₙ 2 : IProp TestGF) ⊢ £ 1 ∗ £ 1 := by
  rw [← lc_eq]
  exact (lc_split (n := 1) (m := 1)).mp

/-- `£ 1` strips the later from the content of an invariant opened with `iinv`. -/
example (P : IProp TestGF) [Persistent P] : ⊢ £ 1 -∗ ▷ P -∗ |={⊤}=> P := by
  iintro Hc HP
  imod inv_alloc N ⊤ P $$ HP with #Hinv
  iinv Hinv with HP Hclose
  imod lc_fupd_elim_later $$ Hc HP with #HP
  imod Hclose $$ [] with -
  · inext
    iexact HP
  imodintro
  iexact HP

/-- `lc_split`: two credits pay for two laters. -/
example (P : IProp TestGF) : £ 2 ⊢ ▷ ▷ P -∗ |={⊤}=> P := by
  iintro Hc HP
  icases (lc_split (n := 1) (m := 1)).mp $$ Hc with ⟨H1, H2⟩
  imod lc_fupd_elim_later $$ H1 HP with HP
  imod lc_fupd_elim_later $$ H2 HP with HP
  imodintro
  iexact HP

/-- The proof mode splits credits. -/
example (P : IProp TestGF) : £ 2 ⊢ ▷ ▷ P -∗ |={⊤}=> P := by
  iintro ⟨H1, H2⟩ HP
  imod lc_fupd_elim_later $$ H1 HP with HP
  imod lc_fupd_elim_later $$ H2 HP with HP
  imodintro
  iexact HP

/-- `lc_weaken`. -/
example : (£ 5 : IProp TestGF) ⊢ £ 2 := lc_weaken 2 (by omega)

/-- `£ n` spent on `n` laters. -/
example (P : IProp TestGF) : £ 3 ⊢ ▷^[3] P -∗ |={⊤}=> P := by
  iintro Hc HP
  iapply lc_fupd_add_laterN 3 $$ Hc
  iapply laterN_mono 3 fupd_intro $$ HP

/-- `inext n credit:` spends `n` of the credits on `n` laters. -/
example (P : IProp TestGF) : £ 3 ∗ ▷^[2] P ⊢ |={⊤}=> £ 1 ∗ P := by
  iintro ⟨Hc, HP⟩
  inext 2 credit: Hc
  imodintro
  iframe

end Credits

section Invariants

variable [InvGS TestGF] {N : Namespace}

/-- `inv_alloc` and `inv_acc`. -/
example (P : IProp TestGF) (h : ↑N ⊆ (⊤ : CoPset)) : ▷ P ={⊤}=∗ True := by
  iintro HP
  imod inv_alloc N ⊤ P $$ HP with #Hinv
  imod inv_acc h $$ Hinv with ⟨HP, Hclose⟩
  iapply Hclose $$ HP

/-- `inv_acc_timeless` opens a timeless invariant without a later. -/
example (P : IProp TestGF) [Timeless P] (h : ↑N ⊆ (⊤ : CoPset)) : inv N P ={⊤}=∗ True := by
  iintro #Hinv
  imod inv_acc_timeless h $$ Hinv with ⟨HP, Hclose⟩
  iapply Hclose $$ HP

end Invariants

section CancelableInvariants

variable [InvGS TestGF] {N : Namespace}

/-- A cancelable invariant is allocated, opened with `iinv` and half of its token, and cancelled
with the token joined again. -/
example (P : IProp TestGF) [Persistent P] (h : ↑N ⊆ (⊤ : CoPset)) :
    ⊢ £ 1 -∗ ▷ P ={⊤}=∗ P ∗ ▷ P := by
  iintro Hc HP
  imod CancelableInvariant.alloc ⊤ N P $$ HP with ⟨%γ, #Hinv, Htok⟩
  icases Htok with ⟨Htok1, Htok2⟩
  iinv Hinv $$ Htok1 with ⟨HP, Htok1⟩ Hclose
  imod lc_fupd_elim_later $$ Hc HP with #HP
  imod Hclose $$ [] with -
  · inext
    iexact HP
  icombine Htok1 Htok2 as Htok
  imod CancelableInvariant.cancel ⊤ h $$ Hinv Htok with HP'
  imodintro
  isplitr
  · iexact HP
  · iexact HP'

/-- The token is fractional. -/
example (γ : GName) (q1 q2 : Qp) :
    CancelableInvariant.own (GF := TestGF) γ (q1 + q2) ⊣⊢
      CancelableInvariant.own γ q1 ∗ CancelableInvariant.own γ q2 :=
  (CancelableInvariant.instFractionalOwn (GF := TestGF) γ).fractional q1 q2

end CancelableInvariants

/-! With `Iris` and `Lantana` both open, the unqualified names of the three rules are Iris-Lean's,
and the rules apply to Lantana's credits `£ₙ n`. -/

section Resolution

/--
info: Iris.BIFUpdLaterCredits.lc_fupd_elim_later.{u_1} {PROP : Type u_1} {inst✝ : BI PROP}
  {inst✝¹ : BILaterCredits PROP} {inst✝² : BIFUpdate PROP} [self : BIFUpdLaterCredits PROP]
  {E : CoPset} {P : PROP} : ⊢ £ 1 -∗ ▷ P ={E}=∗ P
-/
#guard_msgs (whitespace := lax) in
#check lc_fupd_elim_later

/--
info: Iris.lc_fupd_add_later.{u_1} {PROP : Type u_1} [BI PROP] [BILaterCredits PROP]
  [BIFUpdate PROP] [BIFUpdLaterCredits PROP] {E1 E2 : CoPset} {P : PROP} :
  ⊢ £ 1 -∗ (▷ |={E1,E2}=> P) ={E1,E2}=∗ P
-/
#guard_msgs (whitespace := lax) in
#check lc_fupd_add_later

/--
info: Iris.lc_fupd_add_laterN.{u_1} {PROP : Type u_1} [BI PROP] [BILaterCredits PROP]
  [BIFUpdate PROP] [BIFUpdLaterCredits PROP] (n : Nat) {E1 E2 : CoPset} {P : PROP} :
  ⊢ £ n -∗ (▷^[n] |={E1,E2}=> P) ={E1,E2}=∗ P
-/
#guard_msgs (whitespace := lax) in
#check lc_fupd_add_laterN

variable [InvGS TestGF] (P : IProp TestGF)

example : ⊢ £ₙ 1 -∗ ▷ P -∗ |={⊤}=> P := lc_fupd_elim_later

example : ⊢ £ₙ 1 -∗ (▷ |={⊤,∅}=> P) -∗ |={⊤,∅}=> P := lc_fupd_add_later

example : ⊢ £ₙ 2 -∗ (▷^[2] |={⊤}=> P) -∗ |={⊤}=> P := lc_fupd_add_laterN 2

end Resolution

/-! The new instances and the cancellation rule use the standard axioms only. -/

/--
info: 'Lantana.uPred_bi_lc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uPred_bi_lc

/--
info: 'Lantana.uPred_bi_fupd_lc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uPred_bi_fupd_lc

/--
info: 'Lantana.CancelableInvariant.cancel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CancelableInvariant.cancel

end LantanaTest.IrisIdioms

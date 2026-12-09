/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all LantanaTest.CrashRegistry.Basic

/-! Tests for the members' operations of the crash registry: a promise made below a member thread
with `Obl.new` between the two halves of the creation, and a second one nested below it; a
promise with the left formula `True`; the discharges, also with the closing as one model update,
and the read; a move from a thread to a promise with `Obl.move` between the halves; a member
added, and a member that ends and terminates; a registered registry opened, a promise made in it
and the registry closed with the link; and the axioms of the operations. -/

namespace LantanaTest.CrashRegistry

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Lantana.CrashRegistry
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- The small group of `Basic` at the namespace `N` and the rank `s`, its implicit arguments
fixed. -/
local notation "smallS " N:max s:max =>
  smallSpec (Expr := Expr) (State := State) (Event := Event) (GF := GF) (Idx := Idx) N s

/-- Every formula guarantees the left reading of the small group's promises. -/
theorem guar_smallSpec_left (N : Namespace) (s : GF.I) (b : Bool) (P : IProp GF) {r : GF.I}
    [HasRank P r] : ⊢ P ⊨ₜ (smallS N s).left b :=
  guar_true

/-- Every formula guarantees the goal reading of the small group's promises. -/
theorem guar_smallSpec_goal (N : Namespace) (s : GF.I) (b : Bool) (Q : IProp GF) {r : GF.I}
    [HasRank Q r] : ⊢ Q ⊨ₜ (smallS N s).goal b :=
  guar_true

variable [CrashRegistryG GF Bool] [StateInterpRank Expr State Event GF] [InvDomain GF]
  [FullDomain GF]

/-- A promise made below a member thread with `Obl.new` between the two halves of the creation,
the thread's bill gaining it, and a second promise nested below the first by the first's
children's record; the four formulas have rank `r`, at most the group's `s`. -/
example (N : Namespace) (s : GF.I) (γ : Names) (tags : OblMap Bool) (j : ThreadId)
    (K B : OblIds) (P₁ Q₁ P₂ Q₂ : IProp GF) {r : GF.I} [HasRank P₁ r] [HasRank Q₁ r]
    [HasRank P₂ r] [HasRank Q₂ r] (hr : r ≤ s) (E : CoPset) :
    live (smallS N s) γ tags ∗
      kids γ (.thread j) K ∗ thCarriers j B ∗ P₁ ∗ P₂ ⊢
      |={E}=>m ∃ k₁ k₂, live (smallS N s) γ (insert (insert tags k₁ true) k₂ false) ∗
        kids γ (.thread j) (K.insert k₁) ∗ thCarriers j (B.insert k₁) ∗
        own γ k₁ true (.thread j) ∗ kids γ (.obl k₁) ((∅ : OblIds).insert k₂) ∗
        own γ k₂ false (.obl k₁) ∗ kids γ (.obl k₂) ∅ ∗
        promisePers (smallS N s) k₁ true ⟨P₁, HasRank.fits_of_le hr⟩
          ⟨Q₁, HasRank.fits_of_le hr⟩ ∗
        promisePers (smallS N s) k₂ false ⟨P₂, HasRank.fits_of_le hr⟩
          ⟨Q₂, HasRank.fits_of_le hr⟩ := by
  iintro ⟨Ho, Hk, HB, HP₁, HP₂⟩
  icases promise_create (E := E) true P₁ Q₁ hr hr $$ Ho Hk with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_thread (GF := GF) j ((smallS N s).layer true)
  imod Obl.new (Expr := Expr) (State := State) E (.thread j) K B _ 1 $$ Hle Kp HB
    with ⟨%k₁, -, Kp, HB, Kk, Oa, -, #W₁⟩
  imod Hcr $$ %k₁ Kp Kk Oa W₁ [] [] HP₁ with ⟨%-, Ho, Hk, Ho₁, Hk₁, #U₁⟩
  · iapply guar_smallSpec_left
  · iapply guar_smallSpec_goal
  icases promise_create (E := E) false P₂ Q₂ hr hr $$ Ho Hk₁ with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_obl (GF := GF) k₁ (ℓq := (smallS N s).layer true)
    (ℓ := (smallS N s).layer false) (Ordinals.Ordinal.le_refl _) $$ W₁
  imod Obl.new (Expr := Expr) (State := State) E (.obl k₁) ∅ ∅ _ 1 $$ Hle Kp []
    with ⟨%k₂, -, Kp, -, Kk, Oa, -, #W₂⟩
  · iempintro
  imod Hcr $$ %k₂ Kp Kk Oa W₂ [] [] HP₂ with ⟨%-, Ho, Hk₁, Ho₂, Hk₂, #U₂⟩
  · iapply guar_smallSpec_left
  · iapply guar_smallSpec_goal
  imodintro
  iexists k₁, k₂
  iframe Ho Hk HB Ho₁ Hk₁ Ho₂ Hk₂ U₁ U₂

/-- A promise with the left formula `True` made below a member thread with `Obl.new` between the
two halves of the creation, which says that the promise was not registered. -/
example (N : Namespace) (s : GF.I) (γ : Names) (tags : OblMap Bool) (j : ThreadId)
    (K B : OblIds) (Q : IProp GF) {r : GF.I} [HasRank Q r] (hr : r ≤ s) (E : CoPset) :
    live (smallS N s) γ tags ∗ kids γ (.thread j) K ∗ thCarriers j B ⊢
      |={E}=>m ∃ k, ⌜get? tags k = none⌝ ∗ live (smallS N s) γ (insert tags k true) ∗
        kids γ (.thread j) (K.insert k) ∗ thCarriers j (B.insert k) ∗ own γ k true (.thread j) ∗
        kids γ (.obl k) ∅ ∗
        promisePers (smallS N s) k true ⟨iprop(True), HasRank.fits_of_le (Rank.zero_le s)⟩
          ⟨Q, HasRank.fits_of_le hr⟩ := by
  iintro ⟨Ho, Hk, HB⟩
  icases promise_create_true (E := E) true Q hr (guar_smallSpec_left N s true _) $$ Ho Hk
    with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_thread (GF := GF) j ((smallS N s).layer true)
  imod Obl.new (Expr := Expr) (State := State) E (.thread j) K B _ 1 $$ Hle Kp HB
    with ⟨%k, -, Kp, HB, Kk, Oa, -, #W⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · iapply guar_smallSpec_goal
  imodintro
  iexists k
  iframe %hk Ho Hk HB Hown Hkk U

/-- The discharge with the left formula dropped, at once, at the mask of the opened registry,
with the promise's own right formula as the discharging resource. -/
example (N : Namespace) (s : GF.I) (E : CoPset) (hN : ↑N ⊆ E) (γ : Names) (tags : OblMap Bool)
    (k : OblId) (p : Parent) (K : OblIds) (P Q : IPropAt GF s) :
    live (smallS N s) γ tags ∗
      own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗ promisePers (smallS N s) k true P Q ∗
      Q.1 ⊢ |={E \ ↑(smallS N s).regN}=>m
        live (smallS N s) γ (delete tags k) ∗ kids γ p (K.erase k) ∗ Q.1 ∗
          Obl.discharged k := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ⟩
  have hN' := (smallS N s).oblN_ndot_subset_diff hN k
  iapply promise_discharge_drop hN' Rank.le_rfl $$ Ho Hown Hkk Hk U [] HQ
  iapply guar_smallSpec_goal

/-- The discharge with the left formula returned: the left formula comes back, and, once the
discharging resource is given, the registry. -/
example (N : Namespace) (s : GF.I) (E : CoPset) (γ : Names) (tags : OblMap Bool) (k : OblId)
    (p : Parent) (K : OblIds) (P Q : IPropAt GF s)
    (hN : ↑((smallS N s).oblN.@k) ⊆ E) :
    live (smallS N s) γ tags ∗
      own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗ promisePers (smallS N s) k true P Q ∗
      Q.1 ⊢ |={E}=>m P.1 ∗ live (smallS N s) γ (delete tags k) ∗ kids γ p (K.erase k) ∗
        Q.1 ∗ Obl.discharged k := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ⟩
  imod promise_discharge (R := Q.1) hN Rank.le_rfl $$ Ho Hown Hkk Hk U [] with H
  · iapply guar_smallSpec_goal
  icases H with ⟨HP, H⟩
  imod H $$ HQ %(E \ ↑((smallS N s).oblN.@k)) with H
  imod H with ⟨Ho, Hk, HQ, D⟩
  imodintro
  iframe HP Ho Hk HQ D

/-- The same discharge with its closing one model update, which `imod` eliminates. -/
example (N : Namespace) (s : GF.I) (E : CoPset) (γ : Names) (tags : OblMap Bool) (k : OblId)
    (p : Parent) (K : OblIds) (P Q : IPropAt GF s)
    (hN : ↑((smallS N s).oblN.@k) ⊆ E) :
    live (smallS N s) γ tags ∗
      own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗ promisePers (smallS N s) k true P Q ∗
      Q.1 ⊢ |={E}=>m P.1 ∗ live (smallS N s) γ (delete tags k) ∗ kids γ p (K.erase k) ∗
        Q.1 ∗ Obl.discharged k := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ⟩
  imod promise_discharge_mupd (R := Q.1) hN Rank.le_rfl $$ Ho Hown Hkk Hk U [] with H
  · iapply guar_smallSpec_goal
  icases H with ⟨HP, H⟩
  imod H $$ HQ with ⟨Ho, Hk, HQ, D⟩
  imodintro
  iframe HP Ho Hk HQ D

/-- The left formula of a promise read and put back: the registry and the record stay, and a
persistent left formula is kept. -/
example (N : Namespace) (s : GF.I) (E : CoPset) (γ : Names) (tags : OblMap Bool) (k : OblId)
    (p : Parent) (P Q : IPropAt GF s) [Persistent P.1]
    (hN : ↑((smallS N s).oblN.@k) ⊆ E) :
    live (smallS N s) γ tags ∗
      own γ k true p ∗ promisePers (smallS N s) k true P Q ⊢
      |={E}=>m live (smallS N s) γ tags ∗ own γ k true p ∗ P.1 := by
  iintro ⟨Ho, Hown, #U⟩
  imod promise_acc hN $$ Ho Hown U with ⟨Ho, Hown, H⟩
  icases H with ⟨#HP, Hclose⟩
  imod Hclose $$ [] with -
  · iexact HP
  imodintro
  iframe Ho Hown HP

/-- The move of a promise from a member thread to a promise of a lower layer, with `Obl.move`
between the two halves: the target's layer is looked up by its tag, which its record shows. -/
example {s : GF.I} (S : Spec Expr State Event Bool s) (hlt : S.layer false < S.layer true)
    (γ : Names) (tags : OblMap Bool) (k q : OblId) (j : ThreadId) (p : Parent) (K₁ K₂ : OblIds)
    (E : CoPset) :
    live S γ tags ∗ own γ k true (.thread j) ∗ own γ q false p ∗ kids γ (.thread j) K₁ ∗
      kids γ (.obl q) K₂ ∗ Obl.fuel k (S.layer true) 1 ⊢@{IProp GF}
      |={E}=>m live S γ tags ∗ own γ k true (.obl q) ∗ own γ q false p ∗
        kids γ (.thread j) (K₁.erase k) ∗ kids γ (.obl q) (K₂.insert k) := by
  iintro ⟨Ho, Hown, Hownq, Hk₁, Hk₂, F⟩
  icases get?_of_own $$ Ho Hownq with ⟨%hq, Ho, Hownq⟩
  icases layer_lookup hq $$ Ho with ⟨Ho, #Wq⟩
  ihave #Hb := Par.below_obl (GF := GF) q hlt $$ Wq
  icases promise_move $$ Ho Hown Hk₁ Hk₂ with ⟨%hk, Kp₁, Kp₂, Hclose⟩
  imod Obl.move (Expr := Expr) (State := State) E (.thread j) (.obl q) K₁ K₂ ∅ k _ hk
    $$ Hb Kp₁ Kp₂ [] F with ⟨-, Kp₁, Kp₂, -⟩
  · iempintro
  imod Hclose $$ Kp₁ Kp₂ with ⟨Ho, Hown, Hk₁, Hk₂⟩
  imodintro
  iframe Ho Hown Hownq Hk₁ Hk₂

/-- A promise's record and its parent's children's record: the promise is among the children,
and the registry and the records stay. -/
example (N : Namespace) (s : GF.I) (γ : Names) (tags : OblMap Bool) (k : OblId) (t : Bool)
    (p : Parent) (K : OblIds) :
    live (smallS N s) γ tags ∗ own γ k t p ∗ kids γ p K ⊢@{IProp GF}
      ⌜k ∈ K⌝ ∗ live (smallS N s) γ tags ∗ own γ k t p ∗ kids γ p K := by
  iintro ⟨Ho, Hown, Hk⟩
  iapply mem_kids_of_own $$ Ho Hown Hk

/-- A member added by the holder's half of the record of the members: its children's record
comes out, and with it the thread is a member. -/
example (N : Namespace) (s : GF.I) (γ : Names) (tags : OblMap Bool) (js : List ThreadId)
    (j : ThreadId) :
    live (smallS N s) γ tags ∗
      members γ js ∗ thActive j ∗ thKids j ∅ ⊢ |==>
      (⌜j ∈ js ++ [j]⌝ ∗ live (smallS N s) γ tags ∗ members γ (js ++ [j]) ∗
        kids γ (.thread j) ∅) := by
  iintro ⟨Ho, Hm, Ha, Kj⟩
  imod member_add $$ Ho Hm Ha Kj with ⟨Ho, Hm, Hk⟩
  imodintro
  iapply mem_of_kids_thread $$ Ho Hm Hk

/-- A member without children ends by its children's record and the holder's half of the record
of the members, and terminates with the handle and the children predicate that come back. -/
example (N : Namespace) (s : GF.I) (γ : Names) (tags : OblMap Bool) (js : List ThreadId)
    (j : ThreadId) (E : CoPset) :
    live (smallS N s) γ tags ∗
      members γ js ∗ kids γ (.thread j) ∅ ⊢
      |={E}=>m live (smallS N s) γ tags ∗ members γ (js.filter (· ≠ j)) ∗ Th.done j := by
  iintro ⟨Ho, Hm, Hk⟩
  imod member_end $$ Ho Hm Hk with ⟨Ho, Hm, Ha, Kj⟩
  imod Th.terminate (Expr := Expr) (State := State) E j $$ Ha Kj with Hd
  imodintro
  iframe Ho Hm Hd

/-- A registered registry opened, a promise made in it below a member thread with `Obl.new`
between the halves, and the registry closed with the link at the new tags; or the group found
crashed. -/
example (N : Namespace) (s : GF.I) (E : CoPset) (hN : ↑N ⊆ E) (γ : Names) (j : ThreadId)
    (K B : OblIds) (P Q : IProp GF) {r r' : GF.I} [HasRank P r] [HasRank Q r'] (hr : r ≤ s)
    (hr' : r' ≤ s) :
    registry (smallS N s) γ ∗
      kids γ (.thread j) K ∗ thCarriers j B ∗ P ⊢
      |={E}=>m (∃ k, kids γ (.thread j) (K.insert k) ∗ thCarriers j (B.insert k) ∗
        own γ k true (.thread j) ∗ kids γ (.obl k) ∅ ∗
        promisePers (smallS N s) k true ⟨P, HasRank.fits_of_le hr⟩
          ⟨Q, HasRank.fits_of_le hr'⟩) ∨
        (smallS N s).dead := by
  iintro ⟨#Hr, Hk, HB, HP⟩
  imod registry_acc ((smallS N s).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, -⟩ | #HD)
  · icases promise_create (E := E \ ↑(smallS N s).regN) true P Q hr hr' $$ Ho Hk
      with ⟨Kp, Hcr⟩
    ihave #Hle := Par.le_thread (GF := GF) j ((smallS N s).layer true)
    imod Obl.new (Expr := Expr) (State := State) _ (.thread j) K B _ 1 $$ Hle Kp HB
      with ⟨%k, -, Kp, HB, Kk, Oa, -, #W⟩
    imod Hcr $$ %k Kp Kk Oa W [] [] HP with ⟨%-, Ho, Hk, Hown, Hkk, #U⟩
    · iapply guar_smallSpec_left
    · iapply guar_smallSpec_goal
    imod Hclose $$ [Ho] with -
    · ileft
      iexists insert tags k true
      iframe Ho
      exact true_intro
    imodintro
    ileft
    iexists k
    iframe Hk HB Hown Hkk U
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iright
    iexact HD

/-! ## Axioms -/

/-- info: 'Lantana.CrashRegistry.promise_create' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.promise_create

/-- info: 'Lantana.CrashRegistry.promise_create_true' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.promise_create_true

/-- info: 'Lantana.CrashRegistry.promise_discharge_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.promise_discharge_drop

/-- info: 'Lantana.CrashRegistry.promise_discharge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.promise_discharge

/-- info: 'Lantana.CrashRegistry.promise_discharge_mupd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.promise_discharge_mupd

/-- info: 'Lantana.CrashRegistry.promise_acc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.promise_acc

/-- info: 'Lantana.CrashRegistry.promise_move' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.promise_move

/-- info: 'Lantana.CrashRegistry.member_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.member_add

/-- info: 'Lantana.CrashRegistry.member_end' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.member_end

end LantanaTest.CrashRegistry

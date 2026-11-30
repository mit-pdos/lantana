/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all LantanaTest.CrashRegistry.Basic

/-! Tests for the members' operations of the crash registry: a promise made below a member thread
with `Obl.new` between the two halves of the creation, and a second one nested below it; a
promise with the left formula `True`; the discharges, also with the closing as one model update,
and the read, their laters paid by credits where they come in the shape of a step; a
move from a thread to a promise with `Obl.move` between the halves; a member added, and a member
that ends and terminates; a registered registry opened, a promise made in it and the registry
closed with the link; and the axioms of the operations. -/

namespace LantanaTest.CrashRegistry

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Lantana.CrashRegistry
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp Lantana.TrSpec

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- The small group of `Basic` at the namespace `N`, its implicit arguments fixed. -/
local notation "smallS " N:max =>
  smallSpec (Expr := Expr) (State := State) (Event := Event) (GF := GF) (Idx := Idx) N

/-- Every formula guarantees the left reading of the small group's promises. -/
theorem guar_smallSpec_left (N : Namespace) (b : Bool) (P : IProp GF) :
    ⊢ P ⊨ₜ (smallS N).left b :=
  guar_true

/-- Every formula guarantees the right reading of the small group's promises. -/
theorem guar_smallSpec_goal (N : Namespace) (b : Bool) (Q : IProp GF) :
    ⊢ Q ⊨ₜ (smallS N).goal b :=
  guar_true

variable [CrashRegistryG GF Bool]

/-- A promise made below a member thread with `Obl.new` between the two halves of the creation,
the thread's bill gaining it, and a second promise nested below the first by the first's
children's record. -/
example (N : Namespace) (γ : Names) (tags : OblMap Bool) (j : ThreadId) (K B : OblIds)
    (P₁ Q₁ P₂ Q₂ : IProp GF) (E : CoPset) :
    opened (smallS N) γ tags ∗
      kids γ (.thread j) K ∗ thCarriers j B ∗ ▷ P₁ ∗ ▷ P₂ ⊢
      |={E}=>m ∃ k₁ k₂, opened (smallS N) γ (insert (insert tags k₁ true) k₂ false) ∗
        kids γ (.thread j) (K.insert k₁) ∗ thCarriers j (B.insert k₁) ∗
        own γ k₁ true (.thread j) ∗ kids γ (.obl k₁) ((∅ : OblIds).insert k₂) ∗
        own γ k₂ false (.obl k₁) ∗ kids γ (.obl k₂) ∅ ∗
        promisePers (smallS N) k₁ true P₁ Q₁ ∗ promisePers (smallS N) k₂ false P₂ Q₂ := by
  iintro ⟨Ho, Hk, HB, HP₁, HP₂⟩
  icases promise_create (E := E) true P₁ Q₁ $$ Ho Hk with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_thread (GF := GF) j ((smallS N).layer true)
  imod Obl.new (Expr := Expr) (State := State) E (.thread j) K B _ 1 $$ Hle Kp HB
    with ⟨%k₁, -, Kp, HB, Kk, Oa, -, #W₁⟩
  imod Hcr $$ %k₁ Kp Kk Oa W₁ [] [] HP₁ with ⟨%-, Ho, Hk, Ho₁, Hk₁, #U₁⟩
  · inext
    iapply guar_smallSpec_left
  · inext
    iapply guar_smallSpec_goal
  icases promise_create (E := E) false P₂ Q₂ $$ Ho Hk₁ with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_obl (GF := GF) k₁ (ℓq := (smallS N).layer true)
    (ℓ := (smallS N).layer false) (Ordinals.Ordinal.le_refl _) $$ W₁
  imod Obl.new (Expr := Expr) (State := State) E (.obl k₁) ∅ ∅ _ 1 $$ Hle Kp []
    with ⟨%k₂, -, Kp, -, Kk, Oa, -, #W₂⟩
  · iempintro
  imod Hcr $$ %k₂ Kp Kk Oa W₂ [] [] HP₂ with ⟨%-, Ho, Hk₁, Ho₂, Hk₂, #U₂⟩
  · inext
    iapply guar_smallSpec_left
  · inext
    iapply guar_smallSpec_goal
  imodintro
  iexists k₁, k₂
  iframe Ho Hk HB Ho₁ Hk₁ Ho₂ Hk₂ U₁ U₂

/-- A promise with the left formula `True` made below a member thread with `Obl.new` between the
two halves of the creation, which says that the promise was not registered. -/
example (N : Namespace) (γ : Names) (tags : OblMap Bool) (j : ThreadId) (K B : OblIds)
    (Q : IProp GF) (E : CoPset) :
    opened (smallS N) γ tags ∗ kids γ (.thread j) K ∗ thCarriers j B ⊢
      |={E}=>m ∃ k, ⌜get? tags k = none⌝ ∗ opened (smallS N) γ (insert tags k true) ∗
        kids γ (.thread j) (K.insert k) ∗ thCarriers j (B.insert k) ∗ own γ k true (.thread j) ∗
        kids γ (.obl k) ∅ ∗ promisePers (smallS N) k true iprop(True) Q := by
  iintro ⟨Ho, Hk, HB⟩
  icases promise_create_true (E := E) true Q (guar_smallSpec_left N true _) $$ Ho Hk
    with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_thread (GF := GF) j ((smallS N).layer true)
  imod Obl.new (Expr := Expr) (State := State) E (.thread j) K B _ 1 $$ Hle Kp HB
    with ⟨%k, -, Kp, HB, Kk, Oa, -, #W⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · inext
    iapply guar_smallSpec_goal
  imodintro
  iexists k
  iframe %hk Ho Hk HB Hown Hkk U

/-- The discharge with the left formula dropped, at once and without a credit, at the mask of
the opened registry, with the promise's own right formula as the discharging resource. -/
example (N : Namespace) (E : CoPset) (hN : ↑N ⊆ E) (γ : Names) (tags : OblMap Bool) (k : OblId)
    (p : Parent) (K : OblIds) (P Q : IProp GF) :
    opened (smallS N) γ tags ∗
      own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗ promisePers (smallS N) k true P Q ∗
      Q ⊢ |={E \ ↑(smallS N).regN}=>m
        opened (smallS N) γ (delete tags k) ∗ kids γ p (K.erase k) ∗ Q ∗ Obl.discharged k := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ⟩
  have hN' := (smallS N).oblN_ndot_subset_diff hN k
  iapply promise_discharge_drop hN' $$ Ho Hown Hkk Hk U [] HQ
  inext
  iapply guar_smallSpec_goal

/-- The discharge with the left formula returned, its later paid by a credit: the left formula
comes back, and, once the discharging resource is given, the registry. -/
example (N : Namespace) (E : CoPset) (γ : Names) (tags : OblMap Bool) (k : OblId) (p : Parent)
    (K : OblIds) (P Q : IProp GF)
    (hN : ↑((smallS N).oblN.@k) ⊆ E) :
    opened (smallS N) γ tags ∗
      own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗ promisePers (smallS N) k true P Q ∗
      Q ∗ £ₙ 1 ⊢ |={E}=>m P ∗ opened (smallS N) γ (delete tags k) ∗ kids γ p (K.erase k) ∗
        Q ∗ Obl.discharged k := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ, LC⟩
  imod promise_discharge (R := Q) hN $$ Ho Hown Hkk Hk U [] with H
  · inext
    iapply guar_smallSpec_goal
  iapply lc_mupd_add_later $$ LC
  inext
  icases H with ⟨HP, H⟩
  imod H $$ HQ %(E \ ↑((smallS N).oblN.@k)) with H
  imod H with ⟨Ho, Hk, HQ, D⟩
  imodintro
  iframe HP Ho Hk HQ D

/-- The same discharge with its closing one model update, which `imod` eliminates. -/
example (N : Namespace) (E : CoPset) (γ : Names) (tags : OblMap Bool) (k : OblId) (p : Parent)
    (K : OblIds) (P Q : IProp GF)
    (hN : ↑((smallS N).oblN.@k) ⊆ E) :
    opened (smallS N) γ tags ∗
      own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗ promisePers (smallS N) k true P Q ∗
      Q ∗ £ₙ 1 ⊢ |={E}=>m P ∗ opened (smallS N) γ (delete tags k) ∗ kids γ p (K.erase k) ∗
        Q ∗ Obl.discharged k := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ, LC⟩
  imod promise_discharge_mupd (R := Q) hN $$ Ho Hown Hkk Hk U [] with H
  · inext
    iapply guar_smallSpec_goal
  iapply lc_mupd_add_later $$ LC
  inext
  icases H with ⟨HP, H⟩
  imod H $$ HQ with ⟨Ho, Hk, HQ, D⟩
  imodintro
  iframe HP Ho Hk HQ D

/-- The left formula of a promise read, its later paid by a credit, and put back: the registry
and the record stay, and a persistent left formula is kept. -/
example (N : Namespace) (E : CoPset) (γ : Names) (tags : OblMap Bool) (k : OblId) (p : Parent)
    (P Q : IProp GF) [Persistent P]
    (hN : ↑((smallS N).oblN.@k) ⊆ E) :
    opened (smallS N) γ tags ∗
      own γ k true p ∗ promisePers (smallS N) k true P Q ∗ £ₙ 1 ⊢
      |={E}=>m opened (smallS N) γ tags ∗ own γ k true p ∗ P := by
  iintro ⟨Ho, Hown, #U, LC⟩
  imod promise_acc hN $$ Ho Hown U with ⟨Ho, Hown, H⟩
  iapply lc_mupd_add_later $$ LC
  inext
  icases H with ⟨#HP, Hclose⟩
  imod Hclose $$ [] with -
  · inext
    iexact HP
  imodintro
  iframe Ho Hown HP

/-- The move of a promise from a member thread to a promise of a lower layer, with `Obl.move`
between the two halves: the target's layer is looked up by its tag, which its record shows. -/
example (S : Spec Expr State Event (GF := GF) Bool) (hlt : S.layer false < S.layer true)
    (γ : Names) (tags : OblMap Bool) (k q : OblId) (j : ThreadId) (p : Parent) (K₁ K₂ : OblIds)
    (E : CoPset) :
    opened S γ tags ∗ own γ k true (.thread j) ∗ own γ q false p ∗ kids γ (.thread j) K₁ ∗
      kids γ (.obl q) K₂ ∗ Obl.fuel k (S.layer true) 1 ⊢
      |={E}=>m opened S γ tags ∗ own γ k true (.obl q) ∗ own γ q false p ∗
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
example (N : Namespace) (γ : Names) (tags : OblMap Bool) (k : OblId) (t : Bool) (p : Parent)
    (K : OblIds) :
    opened (smallS N) γ tags ∗ own γ k t p ∗ kids γ p K ⊢@{IProp GF}
      ⌜k ∈ K⌝ ∗ opened (smallS N) γ tags ∗ own γ k t p ∗ kids γ p K := by
  iintro ⟨Ho, Hown, Hk⟩
  iapply mem_kids_of_own $$ Ho Hown Hk

/-- A member added by the holder's half of the record of the members: its children's record
comes out, and with it the thread is a member. -/
example (N : Namespace) (γ : Names) (tags : OblMap Bool) (js : List ThreadId) (j : ThreadId) :
    opened (smallS N) γ tags ∗
      members γ js ∗ thActive j ∗ thKids j ∅ ⊢ |==>
      (⌜j ∈ js ++ [j]⌝ ∗ opened (smallS N) γ tags ∗ members γ (js ++ [j]) ∗
        kids γ (.thread j) ∅) := by
  iintro ⟨Ho, Hm, Ha, Kj⟩
  imod member_add $$ Ho Hm Ha Kj with ⟨Ho, Hm, Hk⟩
  imodintro
  iapply mem_of_kids_thread $$ Ho Hm Hk

/-- A member without children ends by its children's record and the holder's half of the record
of the members, and terminates with the handle and the children predicate that come back. -/
example (N : Namespace) (γ : Names) (tags : OblMap Bool) (js : List ThreadId) (j : ThreadId)
    (E : CoPset) :
    opened (smallS N) γ tags ∗
      members γ js ∗ kids γ (.thread j) ∅ ⊢
      |={E}=>m opened (smallS N) γ tags ∗ members γ (js.filter (· ≠ j)) ∗ Th.done j := by
  iintro ⟨Ho, Hm, Hk⟩
  imod member_end $$ Ho Hm Hk with ⟨Ho, Hm, Ha, Kj⟩
  imod Th.terminate (Expr := Expr) (State := State) E j $$ Ha Kj with Hd
  imodintro
  iframe Ho Hm Hd

/-- A registered registry opened without a credit, a promise made in it below a member thread
with `Obl.new` between the halves, and the registry closed with the link at the new tags; or the
group found crashed. -/
example (N : Namespace) (E : CoPset) (hN : ↑N ⊆ E) (γ : Names) (j : ThreadId) (K B : OblIds)
    (P Q : IProp GF) :
    registry (smallS N) γ ∗
      kids γ (.thread j) K ∗ thCarriers j B ∗ ▷ P ⊢
      |={E}=>m (∃ k, kids γ (.thread j) (K.insert k) ∗ thCarriers j (B.insert k) ∗
        own γ k true (.thread j) ∗ kids γ (.obl k) ∅ ∗ promisePers (smallS N) k true P Q) ∨
        (smallS N).dead := by
  iintro ⟨#Hr, Hk, HB, HP⟩
  imod registry_acc ((smallS N).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, -⟩ | #HD)
  · icases promise_create (E := E \ ↑(smallS N).regN) true P Q $$ Ho Hk with ⟨Kp, Hcr⟩
    ihave #Hle := Par.le_thread (GF := GF) j ((smallS N).layer true)
    imod Obl.new (Expr := Expr) (State := State) _ (.thread j) K B _ 1 $$ Hle Kp HB
      with ⟨%k, -, Kp, HB, Kk, Oa, -, #W⟩
    imod Hcr $$ %k Kp Kk Oa W [] [] HP with ⟨%-, Ho, Hk, Hown, Hkk, #U⟩
    · inext
      iapply guar_smallSpec_left
    · inext
      iapply guar_smallSpec_goal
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

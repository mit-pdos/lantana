/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Extensions.CrashRegistry.Basic

/-! # Tests of the members' operations of the crash registry

On the small group of `Basic`, at a knowledge of the level: a promise made below a member thread
with `Obl.new` between the two halves of the creation, and a nested one, with left sides of rank
zero and no label, rank bound or right side passed; a promise with the left side `True`; the
discharges and the read; a move from a thread to a promise with `Obl.move` between the halves; a
member added, and a member that ends and terminates; a promise made in a registered registry.
See `docs/crash-registry.md`, §6. -/

@[expose] public noncomputable section

namespace LantanaTest.Extensions.CrashRegistry
open Iris Iris.BI Iris.ProofMode Iris.Std ORA NoStepIndex Formula Lantana Lantana.CrashRegistry
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [Connectives L (Ty.El (Ops := TyOps.none.{2}))] [FragmentIn handles.{3} S] [Handles L]
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Bool × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Bool)))) B]
  (N : Namespace) (s : Ordinal.{0}) (G : L.Know) (E : NSet Name)

/-- A promise made below a member thread with `Obl.new` between the two halves of the creation,
and a second one nested below it. -/
example (γ : Names) (tags : OblMap Bool) (j : ThreadId) (K D : OblIds) (P₁ P₂ : iProp B GF)
    [HasRank P₁ Rank.zero] [HasRank P₂ Rank.zero] :
    live (smallSpec L N s) γ tags ∗ kids γ (.thread j) K ∗ thCarriers j D ∗ P₁ ∗ P₂ ⊢
      L.mupdAt G E E iprop(∃ k₁ k₂,
        live (smallSpec L N s) γ (insert (insert tags k₁ true) k₂ false) ∗
        kids γ (.thread j) (K.insert k₁) ∗ thCarriers j (D.insert k₁) ∗
        own γ k₁ true (.thread j) ∗ kids γ (.obl k₁) ((∅ : OblIds).insert k₂) ∗
        own γ k₂ false (.obl k₁) ∗ kids γ (.obl k₂) ∅ ∗
        promisePers (smallSpec L N s) k₁ true P₁ ∗ promisePers (smallSpec L N s) k₂ false P₂) := by
  iintro ⟨Ho, Hk, HD, HP₁, HP₂⟩
  icases promise_create (G := G) (E := E) true P₁ $$ Ho Hk with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_thread (B := B) (GF := GF) j ((smallSpec L N s).layer true)
  imod Obl.new E (.thread j) K D _ 1 $$ Hle Kp HD with ⟨%k₁, -, Kp, HD, Kk, Oa, -, #W₁⟩
  imod Hcr $$ %k₁ Kp Kk Oa W₁ [] HP₁ with ⟨%-, Ho, Hk, Ho₁, Hk₁, #U₁⟩
  · iapply guarAt_true
  icases promise_create (G := G) (E := E) false P₂ $$ Ho Hk₁ with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_obl k₁ (ℓq := (smallSpec L N s).layer true)
    (ℓ := (smallSpec L N s).layer false) (Ordinals.Ordinal.le_refl _) $$ W₁
  imod Obl.new E (.obl k₁) ∅ ∅ _ 1 $$ Hle Kp [] with ⟨%k₂, -, Kp, -, Kk, Oa, -, #W₂⟩
  · iempintro
  imod Hcr $$ %k₂ Kp Kk Oa W₂ [] HP₂ with ⟨%-, Ho, Hk₁, Ho₂, Hk₂, #U₂⟩
  · iapply guarAt_true
  imodintro
  iexists k₁, k₂
  iframe Ho Hk HD Ho₁ Hk₁ Ho₂ Hk₂ U₁ U₂

/-- A promise with the left side `True` made below a member thread with `Obl.new` between the
two halves of the creation, which says that the promise was not registered. -/
example (γ : Names) (tags : OblMap Bool) (j : ThreadId) (K D : OblIds) :
    live (smallSpec L N s) γ tags ∗ kids γ (.thread j) K ∗ thCarriers j D ⊢
      L.mupdAt G E E iprop(∃ k, ⌜get? tags k = none⌝ ∗
        live (smallSpec L N s) γ (insert tags k true) ∗ kids γ (.thread j) (K.insert k) ∗
        thCarriers j (D.insert k) ∗ own γ k true (.thread j) ∗ kids γ (.obl k) ∅ ∗
        promisePers (smallSpec L N s) k true iprop(True)) := by
  iintro ⟨Ho, Hk, HD⟩
  icases promise_create_true (Y := smallSpec L N s) (G := G) (E := E) true guarAt_true $$ Ho Hk
    with ⟨Kp, Hcr⟩
  ihave #Hle := Par.le_thread (B := B) (GF := GF) j ((smallSpec L N s).layer true)
  imod Obl.new E (.thread j) K D _ 1 $$ Hle Kp HD with ⟨%k, -, Kp, HD, Kk, Oa, -, #W⟩
  imod Hcr $$ %k Kp Kk Oa W with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  imodintro
  iexists k
  iframe %hk Ho Hk HD Hown Hkk U

/-- The discharge with the left side dropped, at once, at the mask of the opened registry, with a
resource of any rank. -/
example (hN : ↑N ⊆ E) (γ : Names) (tags : OblMap Bool) (k : OblId) (p : Parent) (K : OblIds)
    (P Q : iProp B GF) :
    live (smallSpec L N s) γ tags ∗ own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗
      promisePers (smallSpec L N s) k true P ∗ Q ⊢
      L.mupdAt G (E \ ↑(smallSpec L N s).regN) (E \ ↑(smallSpec L N s).regN)
        iprop(live (smallSpec L N s) γ (delete tags k) ∗ kids γ p (K.erase k) ∗ Q ∗
          Obl.discharged k) := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ⟩
  have hN' := (smallSpec L N s).oblN_ndot_subset_diff hN k
  iapply promise_discharge_drop hN' $$ Ho Hown Hkk Hk U [] HQ
  iapply guarAt_true

/-- The discharge with the left side returned: the left side comes back, and, once the
discharging resource is given, the registry. -/
example (γ : Names) (tags : OblMap Bool) (k : OblId) (p : Parent) (K : OblIds) (P Q : iProp B GF)
    (hN : ↑((smallSpec L N s).oblN.@k) ⊆ E) :
    live (smallSpec L N s) γ tags ∗ own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗
      promisePers (smallSpec L N s) k true P ∗ Q ⊢
      L.mupdAt G E E iprop(P ∗ live (smallSpec L N s) γ (delete tags k) ∗ kids γ p (K.erase k) ∗
        Q ∗ Obl.discharged k) := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ⟩
  imod promise_discharge (R := Q) hN $$ Ho Hown Hkk Hk U [] with H
  · iapply guarAt_true
  icases H with ⟨HP, H⟩
  imod H $$ HQ %(E \ ↑((smallSpec L N s).oblN.@k)) with H
  imod H with ⟨Ho, Hk, HQ, D⟩
  imodintro
  iframe HP Ho Hk HQ D

/-- The same discharge with its closing one model update, which `imod` eliminates. -/
example (γ : Names) (tags : OblMap Bool) (k : OblId) (p : Parent) (K : OblIds) (P Q : iProp B GF)
    (hN : ↑((smallSpec L N s).oblN.@k) ⊆ E) :
    live (smallSpec L N s) γ tags ∗ own γ k true p ∗ kids γ (.obl k) ∅ ∗ kids γ p K ∗
      promisePers (smallSpec L N s) k true P ∗ Q ⊢
      L.mupdAt G E E iprop(P ∗ live (smallSpec L N s) γ (delete tags k) ∗ kids γ p (K.erase k) ∗
        Q ∗ Obl.discharged k) := by
  iintro ⟨Ho, Hown, Hkk, Hk, #U, HQ⟩
  imod promise_discharge_mupd (R := Q) hN $$ Ho Hown Hkk Hk U [] with H
  · iapply guarAt_true
  icases H with ⟨HP, H⟩
  imod H $$ HQ with ⟨Ho, Hk, HQ, D⟩
  imodintro
  iframe HP Ho Hk HQ D

/-- The left side of a promise read and put back: the registry and the record stay, and a
persistent left side is kept. -/
example (γ : Names) (tags : OblMap Bool) (k : OblId) (p : Parent) (P : iProp B GF)
    [Persistent P] (hN : ↑((smallSpec L N s).oblN.@k) ⊆ E) :
    live (smallSpec L N s) γ tags ∗ own γ k true p ∗ promisePers (smallSpec L N s) k true P ⊢
      L.mupdAt G E E iprop(live (smallSpec L N s) γ tags ∗ own γ k true p ∗ P) := by
  iintro ⟨Ho, Hown, #U⟩
  imod promise_acc hN $$ Ho Hown U with ⟨Ho, Hown, H⟩
  icases H with ⟨#HP, Hclose⟩
  imod Hclose $$ [] with -
  · iexact HP
  imodintro
  iframe Ho Hown HP

/-- The move of a promise from a member thread to a promise of a lower layer, with `Obl.move`
between the two halves: the target's layer is looked up by its tag, which its record shows. -/
example (Y : Spec L Bool s) (hlt : Y.layer false < Y.layer true) (γ : Names)
    (tags : OblMap Bool) (k q : OblId) (j : ThreadId) (p : Parent) (K₁ K₂ : OblIds) :
    live Y γ tags ∗ own γ k true (.thread j) ∗ own γ q false p ∗ kids γ (.thread j) K₁ ∗
      kids γ (.obl q) K₂ ∗ Obl.fuel k (Y.layer true) 1 ⊢
      L.mupdAt G E E iprop(live Y γ tags ∗ own γ k true (.obl q) ∗ own γ q false p ∗
        kids γ (.thread j) (K₁.erase k) ∗ kids γ (.obl q) (K₂.insert k)) := by
  iintro ⟨Ho, Hown, Hownq, Hk₁, Hk₂, F⟩
  icases get?_of_own $$ Ho Hownq with ⟨%hq, Ho, Hownq⟩
  icases layer_lookup hq $$ Ho with ⟨Ho, #Wq⟩
  ihave #Hb := Par.below_obl q hlt $$ Wq
  icases promise_move $$ Ho Hown Hk₁ Hk₂ with ⟨%hk, Kp₁, Kp₂, Hclose⟩
  imod Obl.move E (.thread j) (.obl q) K₁ K₂ ∅ k _ hk $$ Hb Kp₁ Kp₂ [] F
    with ⟨-, Kp₁, Kp₂, -⟩
  · iempintro
  imod Hclose $$ Kp₁ Kp₂ with ⟨Ho, Hown, Hk₁, Hk₂⟩
  imodintro
  iframe Ho Hown Hownq Hk₁ Hk₂

/-- A promise's record and its parent's children's record: the promise is among the children,
and the registry and the records stay. -/
example (γ : Names) (tags : OblMap Bool) (k : OblId) (t : Bool) (p : Parent) (K : OblIds) :
    live (smallSpec L N s) γ tags ∗ own γ k t p ∗ kids γ p K ⊢
      ⌜k ∈ K⌝ ∗ live (smallSpec L N s) γ tags ∗ own γ k t p ∗ kids γ p K := by
  iintro ⟨Ho, Hown, Hk⟩
  iapply mem_kids_of_own $$ Ho Hown Hk

/-- A member added by the holder's half of the record of the members: its children's record
comes out, and with it the thread is a member. -/
example (γ : Names) (tags : OblMap Bool) (js : List ThreadId) (j : ThreadId) :
    live (smallSpec L N s) γ tags ∗ members γ js ∗ thActive j ∗ thKids j ∅ ⊢ |==>
      (⌜j ∈ js ++ [j]⌝ ∗ live (smallSpec L N s) γ tags ∗ members γ (js ++ [j]) ∗
        kids γ (.thread j) ∅) := by
  iintro ⟨Ho, Hm, Ha, Kj⟩
  imod member_add $$ Ho Hm Ha Kj with ⟨Ho, Hm, Hk⟩
  imodintro
  iapply mem_of_kids_thread $$ Ho Hm Hk

/-- A member without children ends by its children's record and the holder's half of the record
of the members, and terminates with the handle and the children predicate that come back. -/
example (γ : Names) (tags : OblMap Bool) (js : List ThreadId) (j : ThreadId) :
    live (smallSpec L N s) γ tags ∗ members γ js ∗ kids γ (.thread j) ∅ ⊢
      L.mupdAt G E E iprop(live (smallSpec L N s) γ tags ∗ members γ (js.filter (· ≠ j)) ∗
        Th.done j) := by
  iintro ⟨Ho, Hm, Hk⟩
  imod member_end $$ Ho Hm Hk with ⟨Ho, Hm, Ha, Kj⟩
  imod Th.terminate E j $$ Ha Kj with Hd
  imodintro
  iframe Ho Hm Hd

/-- A registered registry opened, a promise made in it below a member thread, and the registry
closed with the link at the new tags; or the group found crashed. -/
example (hN : ↑N ⊆ E) (γ : Names) (j : ThreadId) (K D : OblIds) (P : iProp B GF)
    [HasRank P Rank.zero] :
    registry (smallSpec L N s) γ ∗ kids γ (.thread j) K ∗ thCarriers j D ∗ P ⊢
      L.mupdAt G E E iprop((∃ k, kids γ (.thread j) (K.insert k) ∗ thCarriers j (D.insert k) ∗
        own γ k true (.thread j) ∗ kids γ (.obl k) ∅ ∗
        promisePers (smallSpec L N s) k true P) ∨ (smallSpec L N s).dead.pred G) := by
  iintro ⟨#Hr, Hk, HD, HP⟩
  imod registry_acc (G := G) ((smallSpec L N s).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, -⟩ | #Hd)
  · icases promise_create (G := G) (E := E \ ↑(smallSpec L N s).regN) true P $$ Ho Hk
      with ⟨Kp, Hcr⟩
    ihave #Hle := Par.le_thread (B := B) (GF := GF) j ((smallSpec L N s).layer true)
    imod Obl.new _ (.thread j) K D _ 1 $$ Hle Kp HD with ⟨%k, -, Kp, HD, Kk, Oa, -, #W⟩
    imod Hcr $$ %k Kp Kk Oa W [] HP with ⟨%-, Ho, Hk, Hown, Hkk, #U⟩
    · iapply guarAt_true
    imod Hclose $$ [Ho] with -
    · ileft
      iexists insert tags k true
      iframe Ho
    imodintro
    ileft
    iexists k
    iframe Hk HD Hown Hkk U
  · imod Hclose $$ [] with -
    · iright
      iexact Hd
    imodintro
    iright
    iexact Hd

end LantanaTest.Extensions.CrashRegistry

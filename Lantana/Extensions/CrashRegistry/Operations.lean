/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Extensions.CrashRegistry.Basic
public import Lantana.Prelude.BigOp

/-! # The crash registry: the members' operations

The operations on a live registry, between `registry_acc` and its closing, at a knowledge `G` of
the level: a promise is made, discharged, read and moved, and a member is added or ends.
Guarantees are at the level `s` of the promises. A promise's left side is a proposition with a
rank in the bound of the level, found by instance search. See `docs/crash-registry.md`, §6.

## Main statements
`promise_create`, `promise_discharge_drop`, `promise_discharge`, `promise_discharge_mupd`,
`promise_acc`, `promise_move`, `member_add`, `member_end` -/

@[expose] public noncomputable section

namespace Lantana
namespace CrashRegistry

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex Formula
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {L : Level S A B GF r} {Tag : Type} {s : Ordinal.{0}}

private theorem get?_eq_none_of_nodes {C : ParentMap OblIds} {p : Parent} {K : OblIds} :
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ⊢@{iProp B GF} Par.kids p K -∗
      ⌜get? C p = none⌝ := by
  iintro HN Kp
  cases h : get? C p with
  | none => ipureintro; rfl
  | some K' =>
    icases BigSepM.bigSepM_lookup (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) h $$ HN
      with ⟨Kp', -⟩
    iexfalso
    iapply Par.kids_excl p _ _ $$ Kp Kp'

private theorem Wf.mem_of_get? {js : List ThreadId} {M : OblMap (Tag × Parent)}
    {C : ParentMap OblIds} {l : List (OblId × Tag)} {k : OblId} {t : Tag} {p : Parent}
    {K : OblIds} (hwf : Wf js M C l) (hk : get? M k = some (t, p)) (hp : get? C p = some K) :
    k ∈ K := by
  obtain ⟨K', hK', hkK'⟩ := hwf.mem_of_parent k t p hk
  exact Option.some.inj (hK'.symm.trans hp) ▸ hkK'

variable [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Tag × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) B]
  {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El] {Y : Spec L Tag s}
  {γ : Names} {G : L.Know} {tags : OblMap Tag} {E : NSet Name} {k : OblId} {t : Tag}
  {p p₁ p₂ : Parent} {K K₁ K₂ : OblIds} {P R : iProp B GF} {js : List ThreadId} {j : ThreadId}

/-! ## What the records show -/

/-- The tag of a promise is registered, from its record. -/
theorem get?_of_own :
    live Y γ tags ⊢ own γ k t p -∗ ⌜get? tags k = some t⌝ ∗ live Y γ tags ∗ own γ k t p := by
  refine wand_intro (persistent_entails_right ?_)
  unfold live core
  iintro ⟨⟨%l, -, ⟨%js, %M, %C, %⟨-, htags⟩, -, HR, -⟩, -⟩, Ho⟩
  icases own_lookup $$ HR Ho with %h
  ipureintro
  rw [← htags, get?_tagsOf, h]
  rfl

/-- A member, from its children's record and the holder's half of the record of the members. -/
theorem mem_of_kids_thread :
    live Y γ tags ⊢ members γ js -∗ kids γ (.thread j) K -∗
      ⌜j ∈ js⌝ ∗ live Y γ tags ∗ members γ js ∗ kids γ (.thread j) K := by
  refine wand_intro (wand_intro ((persistent_entails_right ?_).trans (sep_mono_right sep_assoc.1)))
  unfold live core
  iintro ⟨⟨⟨%l, -, ⟨%js', %M, %C, %⟨hwf, -⟩, Hm', -, HC, -⟩, -⟩, Hm⟩, Hk⟩
  icases members_agree _ _ _ $$ Hm Hm' with %hjs
  icases kids_lookup $$ HC Hk with %h
  ipureintro
  rw [hjs]
  exact hwf.mem_of_thread j K h

/-- A promise is among the children of its parent, from its record and its parent's children's
record. -/
theorem mem_kids_of_own :
    live Y γ tags ⊢ own γ k t p -∗ kids γ p K -∗
      ⌜k ∈ K⌝ ∗ live Y γ tags ∗ own γ k t p ∗ kids γ p K := by
  refine wand_intro (wand_intro ((persistent_entails_right ?_).trans (sep_mono_right sep_assoc.1)))
  unfold live core
  iintro ⟨⟨⟨%l, -, ⟨%js, %M, %C, %⟨hwf, -⟩, -, HR, HC, -⟩, -⟩, Ho⟩, Hk⟩
  icases own_lookup $$ HR Ho with %hk
  icases kids_lookup $$ HC Hk with %hp
  ipureintro
  exact hwf.mem_of_get? hk hp

/-- A promise recorded in a live registry is not discharged: the registry holds half of its
assignment. -/
theorem own_discharged_false :
    live Y γ tags ⊢ own γ k t p -∗ Obl.discharged k -∗ False := by
  unfold live core
  iintro ⟨%l, -, ⟨%js, %M, %C, -, -, HR, -, -, HA⟩, -⟩ Ho #Hd
  icases own_lookup $$ HR Ho with %hk
  icases BigSepM.bigSepM_lookup (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (Y.layer x.1))) hk $$ HA with ⟨Oa, -⟩
  iapply Obl.assigned_discharged_false $$ Oa Hd

/-! ## The promises -/

variable (t P) in
/-- A promise with tag `t` and left side `P`, a proposition with a rank in the bound of the
level, made below the node `p` by its children's record: the model's children predicate of `p`
out, for `Obl.new`, and back with the new obligation `k`, which becomes the promise and was not
registered before. -/
theorem promise_create {r' : Ordinal.{2}} [HasRank P r'] [RankIn r' L.bound] :
    live Y γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (Y.layer t) -∗ L.guarAt G s P (Y.left t) -∗ P -∗
        L.mupdAt G E E iprop(⌜get? tags k = none⌝ ∗ live Y γ (insert tags k t) ∗
          kids γ p (K.insert k) ∗ own γ k t p ∗ kids γ (.obl k) ∅ ∗ promisePers Y k t P) := by
  have hP : Fits r P := (HasRank.fits (P := P)).mono (Rank.lt_succ_iff.1 RankIn.lt)
  haveI := leftCode_means (L := L) hP
  unfold live core
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %⟨hwf, htags⟩, Hm, HR, HC, HN, HA⟩, HB⟩ Hk
  subst htags
  icases kids_lookup $$ HC Hk with %hp
  icases (BigSepM.bigSepM_delete (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) hp).1 $$ HN
    with ⟨⟨Kp, Hh⟩, HN⟩
  iframe Kp
  iintro %k Kp Kk Oa #W #HG HP
  by_cases hpk : p = .obl k
  · subst hpk
    iexfalso
    iapply Par.kids_excl _ _ _ $$ Kp Kk
  icases get?_eq_none_of_nodes $$ HN Kk with %hk
  rw [get?_delete_ne hpk] at hk
  have hMk : get? M k = none := by
    cases h : get? M k with
    | none => rfl
    | some x =>
      obtain ⟨K', hK'⟩ := (hwf.obl_iff k).2 ⟨x, h⟩
      rw [hK'] at hk
      cases hk
  have hk' : get? (insert C p (K.insert k)) (.obl k) = none := by
    rw [get?_insert_ne hpk]
    exact hk
  imod Level.untilIPersAs_init (P := fun _ => P) (E := E) s (Y.oblN.@k) (leftCode L P) (Y.left t)
    (Y.goal t) $$ Oa HG HP with ⟨Oa, #U⟩
  imod own_insert k t p hMk $$ HR with ⟨HR, Ho⟩
  imod kids_update (K.insert k) $$ HC Hk with ⟨HC, Hk⟩
  imod kids_insert (.obl k) ∅ hk' $$ HC with ⟨HC, Hkk⟩
  imod logAuth_app [(k, t)] $$ Hl with Hl
  imodintro
  iframe Hk Ho Hkk
  isplitr
  · ipureintro
    rw [get?_tagsOf, hMk]
    rfl
  isplitl
  · iexists l ++ [(k, t)]
    iframe Hl
    isplitr [HB]
    · iexists js, insert M k (t, p), insert (insert C p (K.insert k)) (.obl k) ∅
      isplitr
      · ipureintro
        exact ⟨hwf.insert_promise hp hk, tagsOf_insert⟩
      iframe Hm HR HC
      isplitl [HN Kp Kk Hh]
      · iapply (BigSepM.bigSepM_insert hk').2
        isplitl [Kk]
        · iframe Kk
          iempintro
        iapply BigSepM.bigSepM_insert_delete.2
        iframe HN Kp Hh
      · iapply (BigSepM.bigSepM_insert hMk).2
        iframe Oa W HA
    · iapply BigSepL.bigSepL_snoc.2
      iframe HB
      iexists repr r P
      unfold promisePers
      rw [lift_repr hP]
      iframe U
      ipureintro
      exact hP
  · unfold promisePers
    iframe U
    ipureintro
    exact hP

variable (t) in
/-- A promise with tag `t` and the left side `True`, for a tag whose left reading `True`
guarantees: `promise_create` without the left side and its guarantee. -/
theorem promise_create_true (hleft : ⊢ L.guarAt G s iprop(True) (Y.left t)) :
    live Y γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (Y.layer t) -∗
        L.mupdAt G E E iprop(⌜get? tags k = none⌝ ∗ live Y γ (insert tags k t) ∗
          kids γ p (K.insert k) ∗ own γ k t p ∗ kids γ (.obl k) ∅ ∗
          promisePers Y k t iprop(True)) := by
  iintro Ho Hk
  icases promise_create (G := G) (E := E) t iprop(True) $$ Ho Hk with ⟨Kp, Hcr⟩
  iframe Kp
  iintro %k Kp Kk Oa #W
  iapply Hcr $$ %k Kp Kk Oa W [] []
  · iapply hleft
  · itrivial

/-- A leaf promise taken out by its records: the registry's half of its assignment and the
model's children predicates of the promise and of its parent out, and the registry without the
promise back once its parent's predicate has lost it. -/
private theorem leaf_acc :
    live Y γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K ==∗
      ⌜k ∈ K⌝ ∗ Obl.assigned k (Qp.half 1) ∗ Par.kids p K ∗ oblKids k ∅ ∗
        (Par.kids p (K.erase k) -∗ live Y γ (delete tags k) ∗ kids γ p (K.erase k)) := by
  unfold live core
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %⟨hwf, htags⟩, Hm, HR, HC, HN, HA⟩, HB⟩ Ho Hkk Hk
  subst htags
  icases own_lookup $$ HR Ho with %hk
  icases kids_lookup $$ HC Hkk with %hkk
  icases kids_lookup $$ HC Hk with %hp
  have hkK : k ∈ K := hwf.mem_of_get? hk hp
  have hpk : p ≠ .obl k := fun h => by
    rw [h, hkk] at hp
    cases hp
    exact Std.ExtTreeSet.not_mem_empty hkK
  have hp' : get? (delete C (.obl k)) p = some K := by
    rw [get?_delete_ne (Ne.symm hpk)]
    exact hp
  icases (BigSepM.bigSepM_delete (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) hkk).1 $$ HN
    with ⟨⟨Kk, -⟩, HN⟩
  icases BigSepM.bigSepM_insert_acc (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) hp' $$ HN
    with ⟨⟨Kp, Hh⟩, HN⟩
  icases (BigSepM.bigSepM_delete (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (Y.layer x.1))) hk).1 $$ HA with ⟨⟨Oa, -⟩, HA⟩
  imod own_delete $$ HR Ho with HR
  imod kids_delete $$ HC Hkk with HC
  imod kids_update (K.erase k) $$ HC Hk with ⟨HC, Hk⟩
  imodintro
  iframe %hkK Oa Kp Kk
  iintro Kp
  iframe Hk
  iexists l
  iframe Hl HB
  iexists js, delete M k, insert (delete C (.obl k)) p (K.erase k)
  isplitr
  · ipureintro
    exact ⟨hwf.delete_promise hk hkk hp, tagsOf_delete⟩
  iframe Hm HR HC HA
  iapply HN
  iframe Kp Hh

/-- The discharge of a leaf promise with a resource `R` that guarantees its goal's reading at the
level of the promises, at once: its records go, `R` is given back, and its left side is
dropped. -/
theorem promise_discharge_drop (hN : ↑(Y.oblN.@k) ⊆ E) :
    live Y γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers Y k t P -∗ L.guarAt G s R (Y.goal t) -∗ R -∗
      L.mupdAt G E E iprop(live Y γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗
        Obl.discharged k) := by
  iintro Ho Hown Hkk Hk #U #HG HX
  imod leaf_acc $$ Ho Hown Hkk Hk with ⟨%hkK, Oa, Kp, Kk, Hclose⟩
  unfold promisePers
  icases U with ⟨%-, #U⟩
  imod Level.untilIPersAs_discharge_drop p K hkK hN $$ U Oa Kp Kk HG HX with ⟨HX, Kp, #D⟩
  icases Hclose $$ Kp with ⟨Ho, Hk⟩
  imodintro
  iframe Ho Hk HX D

/-- The discharge of a leaf promise in the shape of a step: its left side, and then, with a
resource `R` that guarantees its goal's reading at the level of the promises, its records go and
`R` is given back. -/
theorem promise_discharge (hN : ↑(Y.oblN.@k) ⊆ E) :
    live Y γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers Y k t P -∗ L.guarAt G s R (Y.goal t) -∗
      L.fupdAt G E (E \ ↑(Y.oblN.@k)) iprop(P ∗ (R -∗ ∀ E' : NSet Name, L.mupdAt G E' E'
        (L.fupdAt G (E \ ↑(Y.oblN.@k)) E iprop(live Y γ (delete tags k) ∗
          kids γ p (K.erase k) ∗ R ∗ Obl.discharged k)))) := by
  iintro Ho Hown Hkk Hk #U #HG
  imod leaf_acc $$ Ho Hown Hkk Hk with ⟨%hkK, Oa, Kp, Kk, Hclose⟩
  unfold promisePers
  icases U with ⟨%hP, #U⟩
  haveI := leftCode_means (L := L) hP
  imod Level.untilIPersAs_discharge (P := fun _ => P) hN $$ U Oa HG with H
  imodintro
  icases H with ⟨HP, Hdis⟩
  iframe HP
  iintro HX %E'
  imod Hdis $$ %p %K %hkK Kp Kk HX %E' with H
  imodintro
  imod H with ⟨HX, Kp, #D⟩
  icases Hclose $$ Kp with ⟨Ho, Hk⟩
  imodintro
  iframe Ho Hk HX D

/-- The discharge of a leaf promise in the shape of a step, `promise_discharge` with its closing
one model update from the opened mask back to `E`. -/
theorem promise_discharge_mupd (hN : ↑(Y.oblN.@k) ⊆ E) :
    live Y γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers Y k t P -∗ L.guarAt G s R (Y.goal t) -∗
      L.fupdAt G E (E \ ↑(Y.oblN.@k)) iprop(P ∗ (R -∗ L.mupdAt G (E \ ↑(Y.oblN.@k)) E
        iprop(live Y γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k))) := by
  iintro Ho Hown Hkk Hk #U #HG
  imod promise_discharge hN $$ Ho Hown Hkk Hk U HG with H
  imodintro
  icases H with ⟨HP, Hdis⟩
  iframe HP
  iintro HX
  iapply mupd_fupd_right
  iapply Hdis $$ HX

/-- Reading the left side of a promise: the left side and the closing. -/
theorem promise_acc (hN : ↑(Y.oblN.@k) ⊆ E) :
    live Y γ tags ⊢ own γ k t p -∗ promisePers Y k t P -∗
      L.fupdAt G E (E \ ↑(Y.oblN.@k)) iprop(live Y γ tags ∗ own γ k t p ∗
        (P ∗ (P -∗ L.fupdAt G (E \ ↑(Y.oblN.@k)) E emp))) := by
  unfold live core promisePers
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %hwf, Hm, HR, HC, HN, HA⟩, HB⟩ Ho #U
  icases U with ⟨%hP, #U⟩
  haveI := leftCode_means (L := L) hP
  icases own_lookup $$ HR Ho with %hk
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (Y.layer x.1))) hk).1 $$ HA with ⟨⟨Oa, #W⟩, HA⟩
  imod Level.untilIPersAs_acc (P := fun _ => P) hN $$ U Oa with ⟨Oa, H⟩
  imodintro
  iframe Ho H
  iexists l
  iframe Hl HB
  iexists js, M, C
  iframe %hwf Hm HR HC HN
  iapply HA
  iframe Oa W

/-- The move of the promise `k` from the node `p₁` to the node `p₂` by their children's records:
the model's children predicates of both out, for `Obl.move`, and back changed. -/
theorem promise_move :
    live Y γ tags ⊢ own γ k t p₁ -∗ kids γ p₁ K₁ -∗ kids γ p₂ K₂ -∗
      ⌜k ∈ K₁⌝ ∗ Par.kids p₁ K₁ ∗ Par.kids p₂ K₂ ∗
      (Par.kids p₁ (K₁.erase k) -∗ Par.kids p₂ (K₂.insert k) ==∗
        live Y γ tags ∗ own γ k t p₂ ∗ kids γ p₁ (K₁.erase k) ∗ kids γ p₂ (K₂.insert k)) := by
  unfold live core
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %⟨hwf, htags⟩, Hm, HR, HC, HN, HA⟩, HB⟩ Ho Hk₁ Hk₂
  icases own_lookup $$ HR Ho with %hk
  icases kids_lookup $$ HC Hk₁ with %h₁
  icases kids_lookup $$ HC Hk₂ with %h₂
  icases kids_ne $$ Hk₁ Hk₂ with %hne
  have hkK : k ∈ K₁ := hwf.mem_of_get? hk h₁
  icases bigSepM_insert_acc_2 (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p))
    hne h₁ h₂ $$ HN with ⟨⟨Kp₁, Hh₁⟩, ⟨Kp₂, Hh₂⟩, HN⟩
  iframe %hkK Kp₁ Kp₂
  iintro Kp₁ Kp₂
  imod own_update p₂ $$ HR Ho with ⟨HR, Ho⟩
  imod kids_update (K₁.erase k) $$ HC Hk₁ with ⟨HC, Hk₁⟩
  imod kids_update (K₂.insert k) $$ HC Hk₂ with ⟨HC, Hk₂⟩
  imodintro
  iframe Ho Hk₁ Hk₂
  iexists l
  iframe Hl HB
  iexists js, insert M k (t, p₂), insert (insert C p₁ (K₁.erase k)) p₂ (K₂.insert k)
  isplitr
  · ipureintro
    exact ⟨hwf.move hk h₁ h₂ hne, by rw [tagsOf_insert_of_get? hk]; exact htags⟩
  iframe Hm HR HC
  isplitl [HN Kp₁ Kp₂ Hh₁ Hh₂]
  · iapply HN $$ [Kp₁ Hh₁] [Kp₂ Hh₂]
    · iframe Kp₁ Hh₁
    · iframe Kp₂ Hh₂
  icases BigSepM.bigSepM_insert_acc (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (Y.layer x.1))) hk $$ HA with ⟨Hx, HA⟩
  iapply HA
  iexact Hx

/-! ## The members -/

/-- A member added with its node, by the holder's half of the record of the members: the thread's
handle and children predicate go to the registry, and its children's record comes out. -/
theorem member_add :
    live Y γ tags ⊢ members γ js -∗ thActive j -∗ thKids j ∅ ==∗
      live Y γ tags ∗ members γ (js ++ [j]) ∗ kids γ (.thread j) ∅ := by
  unfold live core
  iintro ⟨%l, Hl, ⟨%js', %M, %C, %⟨hwf, htags⟩, Hm', HR, HC, HN, HA⟩, HB⟩ Hm Ha Kj
  icases members_agree _ _ _ $$ Hm Hm' with %hjs
  subst hjs
  icases get?_eq_none_of_nodes $$ HN Kj with %hj
  imod members_update _ _ (js ++ [j]) $$ Hm Hm' with ⟨Hm, Hm'⟩
  imod kids_insert (.thread j) ∅ hj $$ HC with ⟨HC, Hk⟩
  imodintro
  iframe Hk
  isplitr [Hm]
  · iexists l
    iframe Hl HB
    iexists js ++ [j], M, insert C (.thread j) ∅
    isplitr
    · ipureintro
      exact ⟨hwf.insert_thread hj, htags⟩
    iframe Hm' HR HC HA
    iapply (BigSepM.bigSepM_insert hj).2
    simp only [nodeHandle]
    iframe HN Kj Ha
  · iexact Hm

/-- A member with no children ends, by its children's record and the holder's half of the record
of the members: its handle and children predicate come back, for `Th.terminate`. -/
theorem member_end :
    live Y γ tags ⊢ members γ js -∗ kids γ (.thread j) ∅ ==∗
      live Y γ tags ∗ members γ (js.filter (· ≠ j)) ∗ thActive j ∗ thKids j ∅ := by
  unfold live core
  iintro ⟨%l, Hl, ⟨%js', %M, %C, %⟨hwf, htags⟩, Hm', HR, HC, HN, HA⟩, HB⟩ Hm Hk
  icases members_agree _ _ _ $$ Hm Hm' with %hjs
  subst hjs
  icases kids_lookup $$ HC Hk with %hj
  icases (BigSepM.bigSepM_delete (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) hj).1 $$ HN
    with ⟨⟨Kj, Ha⟩, HN⟩
  imod members_update _ _ (js.filter (· ≠ j)) $$ Hm Hm' with ⟨Hm, Hm'⟩
  imod kids_delete $$ HC Hk with HC
  imodintro
  simp only [nodeHandle]
  iframe Ha Kj
  isplitr [Hm]
  · iexists l
    iframe Hl HB
    iexists js.filter (· ≠ j), M, delete C (.thread j)
    isplitr
    · ipureintro
      exact ⟨hwf.delete_thread hj, htags⟩
    iframe Hm' HR HC HN HA
  · iexact Hm

end CrashRegistry
end Lantana

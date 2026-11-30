/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CrashRegistry.Basic

/-! # The crash registry: the members' operations

The operations on an opened registry `opened S γ tags`, each used between `registry_acc` and its
closing. A promise is made below a node by the node's children's record (`promise_create`, and
`promise_create_true` for the left formula `True`), discharged with its left formula dropped
(`promise_discharge_drop`) or returned in the shape of a step (`promise_discharge`, and
`promise_discharge_mupd` whose closing is one model update), its left formula read
(`promise_acc`), and moved to another node (`promise_move`). A member is added (`member_add`) or
ends (`member_end`) with the holder's half of the record of the members. The records give, with
the opened registry, a promise's tag (`get?_of_own`), a member's membership
(`mem_of_kids_thread`) and a promise's place among its parent's children (`mem_kids_of_own`).

Creation and the move are accessors: they hand out the model's children predicates of the nodes
involved, for `Obl.new` or `Obl.move` to run between the halves, and take them back changed.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrSpec Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {Tag : Type}

/-- A map of nodes has no entry at a node whose children predicate is at hand. -/
private theorem get?_eq_none_of_nodes {C : ParentMap OblIds} {p : Parent} {K : OblIds} :
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ⊢@{IProp GF} Par.kids p K -∗
      ⌜get? C p = none⌝ := by
  iintro HN Kp
  cases h : get? C p with
  | none => ipureintro; rfl
  | some K' =>
    icases BigSepM.bigSepM_lookup (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) h $$ HN
      with ⟨Kp', -⟩
    iexfalso
    iapply Par.kids_excl p _ _ $$ Kp Kp'

/-- A registered promise is among the recorded children of its recorded parent. -/
private theorem Wf.mem_of_get? {js : List ThreadId} {M : OblMap (Tag × Parent)}
    {C : ParentMap OblIds} {l : List (OblId × Tag)} {k : OblId} {t : Tag} {p : Parent}
    {K : OblIds} (hwf : Wf js M C l) (hk : get? M k = some (t, p)) (hp : get? C p = some K) :
    k ∈ K := by
  obtain ⟨K', hK', hkK'⟩ := hwf.mem_of_parent k t p hk
  exact Option.some.inj (hK'.symm.trans hp) ▸ hkK'

variable [CrashRegistryG GF Tag] {S : Spec Expr State Event (GF := GF) Tag} {γ : Names}
  {tags : OblMap Tag} {E : CoPset} {k : OblId} {t : Tag} {p p₁ p₂ : Parent}
  {K K₁ K₂ : OblIds} {P Q R : IProp GF} {js : List ThreadId} {j : ThreadId}

/-! ## What the records show -/

/-- The tag of a promise, from its record. -/
theorem get?_of_own :
    opened S γ tags ⊢ own γ k t p -∗ ⌜get? tags k = some t⌝ ∗ opened S γ tags ∗ own γ k t p := by
  refine wand_intro (persistent_entails_right ?_)
  unfold opened core own recordAuth
  iintro ⟨⟨%l, -, ⟨%js, %M, %C, %⟨-, htags⟩, -, HR, -⟩, -⟩, Ho⟩
  icases ghost_map_lookup $$ HR Ho with %h
  ipureintro
  rw [← htags, get?_tagsOf, h]
  rfl

/-- A member, from its children's record and the holder's half of the record of the members. -/
theorem mem_of_kids_thread :
    opened S γ tags ⊢ members γ js -∗ kids γ (.thread j) K -∗
      ⌜j ∈ js⌝ ∗ opened S γ tags ∗ members γ js ∗ kids γ (.thread j) K := by
  refine wand_intro (wand_intro ((persistent_entails_right ?_).trans (sep_mono_right sep_assoc.1)))
  unfold opened core kids kidsAuth
  iintro ⟨⟨⟨%l, -, ⟨%js', %M, %C, %⟨hwf, -⟩, Hm', -, HC, -⟩, -⟩, Hm⟩, Hk⟩
  icases members_agree _ _ _ $$ Hm Hm' with %hjs
  icases ghost_map_lookup $$ HC Hk with %h
  ipureintro
  rw [hjs]
  exact hwf.mem_of_thread j K h

/-- A promise is among the children of its parent, from its record and its parent's children's
record. -/
theorem mem_kids_of_own :
    opened S γ tags ⊢ own γ k t p -∗ kids γ p K -∗
      ⌜k ∈ K⌝ ∗ opened S γ tags ∗ own γ k t p ∗ kids γ p K := by
  refine wand_intro (wand_intro ((persistent_entails_right ?_).trans (sep_mono_right sep_assoc.1)))
  unfold opened core own recordAuth kids kidsAuth
  iintro ⟨⟨⟨%l, -, ⟨%js, %M, %C, %⟨hwf, -⟩, -, HR, HC, -⟩, -⟩, Ho⟩, Hk⟩
  icases ghost_map_lookup $$ HR Ho with %hk
  icases ghost_map_lookup $$ HC Hk with %hp
  ipureintro
  exact hwf.mem_of_get? hk hp

/-- A promise recorded in an opened registry is not discharged: the registry holds half of its
assignment. -/
theorem own_discharged_false :
    opened S γ tags ⊢ own γ k t p -∗ Obl.discharged k -∗ False := by
  unfold opened core own recordAuth
  iintro ⟨%l, -, ⟨%js, %M, %C, -, -, HR, -, -, HA⟩, -⟩ Ho #Hd
  icases ghost_map_lookup $$ HR Ho with %hk
  icases BigSepM.bigSepM_lookup (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (S.layer x.1))) hk $$ HA with ⟨Oa, -⟩
  iapply Obl.assigned_discharged_false $$ Oa Hd

/-! ## The promises -/

/-- A promise with tag `t` and the formulas `P`, `Q` made below the node `p` by its children's
record: the model's children predicate of `p` out, for `Obl.new`, and back with the new
obligation `k`, which becomes the promise and was not registered before. -/
theorem promise_create (t : Tag) (P Q : IProp GF) :
    opened S γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (S.layer t) -∗ ▷ (P ⊨ₜ S.left t) -∗ ▷ (Q ⊨ₜ S.goal t) -∗ ▷ P -∗
        |={E}=>m ⌜get? tags k = none⌝ ∗ opened S γ (insert tags k t) ∗ kids γ p (K.insert k) ∗
          own γ k t p ∗ kids γ (.obl k) ∅ ∗ promisePers S k t P Q := by
  unfold opened core promisePers
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %⟨hwf, htags⟩, Hm, HR, HC, HN, HA⟩, HB⟩ Hk
  subst htags
  unfold kids kidsAuth
  icases ghost_map_lookup $$ HC Hk with %hp
  icases (BigSepM.bigSepM_delete (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) hp).1 $$ HN
    with ⟨⟨Kp, Hh⟩, HN⟩
  iframe Kp
  iintro %k Kp Kk Oa #W #HG₁ #HG₂ HP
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
  imod untilIGuar_init (N := S.oblN.@k) $$ Oa HG₁ HG₂ HP with U
  icases untilIGuar_split $$ U with ⟨Oa, #U⟩
  unfold own recordAuth logAuth
  imod ghost_map_insert k (t, p) hMk $$ HR with ⟨HR, Ho⟩
  imod ghost_map_update (K.insert k) $$ HC Hk with ⟨HC, Hk⟩
  imod ghost_map_insert (Parent.obl k) ∅ hk' $$ HC with ⟨HC, Hkk⟩
  imod MonoList.auth_own_update_app _ [(k, t)] $$ Hl with ⟨Hl, -⟩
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
    · inext
      iapply BigSepL.bigSepL_snoc.2
      iframe HB
      iexists P, Q
      iexact U
  · iexact U

/-- A promise with tag `t`, the left formula `True` and the right formula `Q`, for a tag whose
left reading `True` guarantees: `promise_create` without the left formula and its guarantee. -/
theorem promise_create_true (t : Tag) (Q : IProp GF) (hleft : ⊢ iprop(True) ⊨ₜ S.left t) :
    opened S γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (S.layer t) -∗ ▷ (Q ⊨ₜ S.goal t) -∗
        |={E}=>m ⌜get? tags k = none⌝ ∗ opened S γ (insert tags k t) ∗ kids γ p (K.insert k) ∗
          own γ k t p ∗ kids γ (.obl k) ∅ ∗ promisePers S k t iprop(True) Q := by
  iintro Ho Hk
  icases promise_create (E := E) t iprop(True) Q $$ Ho Hk with ⟨Kp, Hcr⟩
  iframe Kp
  iintro %k Kp Kk Oa #W HG
  iapply Hcr $$ %k Kp Kk Oa W [] HG []
  · inext
    iapply hleft
  · inext
    itrivial

/-- A leaf promise taken out by its records: the registry's half of its assignment and the
model's children predicates of the promise and of its parent out, and the registry without the
promise back once its parent's predicate has lost it. -/
private theorem leaf_acc :
    opened S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K ==∗
      ⌜k ∈ K⌝ ∗ Obl.assigned k (Qp.half 1) ∗ Par.kids p K ∗ oblKids k ∅ ∗
        (Par.kids p (K.erase k) -∗ opened S γ (delete tags k) ∗ kids γ p (K.erase k)) := by
  unfold opened core
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %⟨hwf, htags⟩, Hm, HR, HC, HN, HA⟩, HB⟩ Ho Hkk Hk
  subst htags
  unfold own recordAuth kids kidsAuth
  icases ghost_map_lookup $$ HR Ho with %hk
  icases ghost_map_lookup $$ HC Hkk with %hkk
  icases ghost_map_lookup $$ HC Hk with %hp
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
    Wit.layer k (S.layer x.1))) hk).1 $$ HA with ⟨⟨Oa, -⟩, HA⟩
  imod ghost_map_delete k (t, p) $$ HR Ho with HR
  imod ghost_map_delete (Parent.obl k) ∅ $$ HC Hkk with HC
  imod ghost_map_update (K.erase k) $$ HC Hk with ⟨HC, Hk⟩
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

/-- The discharge of a leaf promise with a resource `R` that guarantees its goal's reading under a
later, at once and with no credit: its records go, `R` is given back, and its left formula is
dropped. -/
theorem promise_discharge_drop (hN : ↑(S.oblN.@k) ⊆ E) :
    opened S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ ▷ (R ⊨ₜ S.goal t) -∗ R -∗
      |={E}=>m opened S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k := by
  iintro Ho Hown Hkk Hk #U #HG HX
  imod leaf_acc $$ Ho Hown Hkk Hk with ⟨%hkK, Oa, Kp, Kk, Hclose⟩
  unfold promisePers
  imod untilIGuarPers_discharge_drop p K hN hkK $$ U Oa Kp Kk HG HX with ⟨HX, Kp, #D⟩
  icases Hclose $$ Kp with ⟨Ho, Hk⟩
  imodintro
  iframe Ho Hk HX D

/-- The discharge of a leaf promise in the shape of a step: its left formula under the later,
and then, with a resource `R` that guarantees its goal's reading, its records go and `R` is
given back. -/
theorem promise_discharge (hN : ↑(S.oblN.@k) ⊆ E) :
    opened S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ ▷ (R ⊨ₜ S.goal t) -∗
      |={E, E \ ↑(S.oblN.@k)}=> ▷ (P ∗ (R -∗ ∀ E' : CoPset, |={E'}=>m |={E \ ↑(S.oblN.@k), E}=>
        (opened S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k))) := by
  iintro Ho Hown Hkk Hk #U #HG
  imod leaf_acc $$ Ho Hown Hkk Hk with ⟨%hkK, Oa, Kp, Kk, Hclose⟩
  unfold promisePers
  imod untilIGuarPers_discharge hN $$ U Oa HG with H
  imodintro
  inext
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
theorem promise_discharge_mupd (hN : ↑(S.oblN.@k) ⊆ E) :
    opened S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ ▷ (R ⊨ₜ S.goal t) -∗
      |={E, E \ ↑(S.oblN.@k)}=> ▷ (P ∗ (R -∗ |={E \ ↑(S.oblN.@k), E}=>m
        (opened S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k))) := by
  iintro Ho Hown Hkk Hk #U #HG
  imod promise_discharge hN $$ Ho Hown Hkk Hk U HG with H
  imodintro
  inext
  icases H with ⟨HP, Hdis⟩
  iframe HP
  iintro HX
  iapply mupd_fupd_right
  iapply Hdis $$ HX

/-- Reading the left formula of a promise in the shape of a step: the formula and the closing
under the same later. -/
theorem promise_acc (hN : ↑(S.oblN.@k) ⊆ E) :
    opened S γ tags ⊢ own γ k t p -∗ promisePers S k t P Q -∗
      |={E, E \ ↑(S.oblN.@k)}=> opened S γ tags ∗ own γ k t p ∗
        ▷ (P ∗ (▷ P ={E \ ↑(S.oblN.@k), E}=∗ True)) := by
  unfold opened core promisePers
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %hwf, Hm, HR, HC, HN, HA⟩, HB⟩ Ho #U
  unfold own recordAuth
  icases ghost_map_lookup $$ HR Ho with %hk
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (S.layer x.1))) hk).1 $$ HA with ⟨⟨Oa, #W⟩, HA⟩
  imod untilIGuarPers_acc hN $$ U Oa with ⟨Oa, H⟩
  imodintro
  iframe Ho H
  iexists l
  iframe Hl HB
  iexists js, M, C
  iframe %hwf Hm HR HC HN
  iapply HA
  iframe Oa W

/-- The move of promise `k` from the node `p₁` to the node `p₂` by their children's records:
the model's children predicates of both out, for `Obl.move`, and back changed. -/
theorem promise_move :
    opened S γ tags ⊢ own γ k t p₁ -∗ kids γ p₁ K₁ -∗ kids γ p₂ K₂ -∗
      ⌜k ∈ K₁⌝ ∗ Par.kids p₁ K₁ ∗ Par.kids p₂ K₂ ∗
      (Par.kids p₁ (K₁.erase k) -∗ Par.kids p₂ (K₂.insert k) ==∗
        opened S γ tags ∗ own γ k t p₂ ∗ kids γ p₁ (K₁.erase k) ∗ kids γ p₂ (K₂.insert k)) := by
  unfold opened core
  iintro ⟨%l, Hl, ⟨%js, %M, %C, %⟨hwf, htags⟩, Hm, HR, HC, HN, HA⟩, HB⟩ Ho Hk₁ Hk₂
  unfold own recordAuth kids kidsAuth
  icases ghost_map_lookup $$ HR Ho with %hk
  icases ghost_map_lookup $$ HC Hk₁ with %h₁
  icases ghost_map_lookup $$ HC Hk₂ with %h₂
  icases ghost_map_elem_ne $$ Hk₁ Hk₂ with %hne
  have hkK : k ∈ K₁ := hwf.mem_of_get? hk h₁
  icases bigSepM_insert_acc_2 (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p))
    hne h₁ h₂ $$ HN with ⟨⟨Kp₁, Hh₁⟩, ⟨Kp₂, Hh₂⟩, HN⟩
  iframe %hkK Kp₁ Kp₂
  iintro Kp₁ Kp₂
  imod ghost_map_update (t, p₂) $$ HR Ho with ⟨HR, Ho⟩
  imod ghost_map_update (K₁.erase k) $$ HC Hk₁ with ⟨HC, Hk₁⟩
  imod ghost_map_update (K₂.insert k) $$ HC Hk₂ with ⟨HC, Hk₂⟩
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
    Wit.layer k (S.layer x.1))) hk $$ HA with ⟨Hx, HA⟩
  iapply HA
  iexact Hx

/-! ## The members -/

/-- A member added with its node, by the holder's half of the record of the members: the thread's
handle and children predicate go to the registry, and its children's record comes out. -/
theorem member_add :
    opened S γ tags ⊢ members γ js -∗ thActive j -∗ thKids j ∅ ==∗
      opened S γ tags ∗ members γ (js ++ [j]) ∗ kids γ (.thread j) ∅ := by
  unfold opened core
  iintro ⟨%l, Hl, ⟨%js', %M, %C, %⟨hwf, htags⟩, Hm', HR, HC, HN, HA⟩, HB⟩ Hm Ha Kj
  icases members_agree _ _ _ $$ Hm Hm' with %hjs
  subst hjs
  icases get?_eq_none_of_nodes $$ HN Kj with %hj
  imod members_update _ _ (js ++ [j]) $$ Hm Hm' with ⟨Hm, Hm'⟩
  unfold kids kidsAuth
  imod ghost_map_insert (Parent.thread j) ∅ hj $$ HC with ⟨HC, Hk⟩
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
    opened S γ tags ⊢ members γ js -∗ kids γ (.thread j) ∅ ==∗
      opened S γ tags ∗ members γ (js.filter (· ≠ j)) ∗ thActive j ∗ thKids j ∅ := by
  unfold opened core
  iintro ⟨%l, Hl, ⟨%js', %M, %C, %⟨hwf, htags⟩, Hm', HR, HC, HN, HA⟩, HB⟩ Hm Hk
  icases members_agree _ _ _ $$ Hm Hm' with %hjs
  subst hjs
  unfold kids kidsAuth
  icases ghost_map_lookup $$ HC Hk with %hj
  icases (BigSepM.bigSepM_delete (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p)) hj).1 $$ HN
    with ⟨⟨Kj, Ha⟩, HN⟩
  imod members_update _ _ (js.filter (· ≠ j)) $$ Hm Hm' with ⟨Hm, Hm'⟩
  imod ghost_map_delete (Parent.thread j) ∅ $$ HC Hk with HC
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

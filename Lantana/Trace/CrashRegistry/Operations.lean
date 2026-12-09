/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CrashRegistry.Basic

/-! # The crash registry: the members' operations

The operations on a live registry `live S γ tags`, between `registry_acc` and its closing:
a promise is made (`promise_create`, `promise_create_true`), discharged (`promise_discharge`,
`promise_discharge_drop`, `promise_discharge_mupd`), read (`promise_acc`) and moved
(`promise_move`), and a member is added (`member_add`) or ends (`member_end`).  The records
give a promise's tag, a member's membership and a promise's place among its parent's children
(`get?_of_own`, `mem_of_kids_thread`, `mem_kids_of_own`).
See `docs/crash-registry.md`, §6. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [InvDomain GF]
  [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {Tag : Type} {s : GF.I}

omit [InvGS GF] [InvDomain GF] in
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

variable [CrashRegistryG GF Tag] {S : Spec Expr State Event Tag s} {γ : Names}
  {tags : OblMap Tag} {E : CoPset} {k : OblId} {t : Tag} {p p₁ p₂ : Parent}
  {K K₁ K₂ : OblIds} {P Q : IPropAt GF s} {R : IProp GF} {r : GF.I} {js : List ThreadId}
  {j : ThreadId}

/-! ## What the records show -/

/-- The tag of a promise, from its record. -/
theorem get?_of_own :
    live S γ tags ⊢ own γ k t p -∗ ⌜get? tags k = some t⌝ ∗ live S γ tags ∗ own γ k t p := by
  refine wand_intro (persistent_entails_right ?_)
  unfold live core own recordAuth
  iintro ⟨⟨%l, -, ⟨%js, %M, %C, %⟨-, htags⟩, -, HR, -⟩, -⟩, Ho⟩
  icases ghost_map_lookup $$ HR Ho with %h
  ipureintro
  rw [← htags, get?_tagsOf, h]
  rfl

/-- A member, from its children's record and the holder's half of the record of the members. -/
theorem mem_of_kids_thread :
    live S γ tags ⊢ members γ js -∗ kids γ (.thread j) K -∗
      ⌜j ∈ js⌝ ∗ live S γ tags ∗ members γ js ∗ kids γ (.thread j) K := by
  refine wand_intro (wand_intro ((persistent_entails_right ?_).trans (sep_mono_right sep_assoc.1)))
  unfold live core kids kidsAuth
  iintro ⟨⟨⟨%l, -, ⟨%js', %M, %C, %⟨hwf, -⟩, Hm', -, HC, -⟩, -⟩, Hm⟩, Hk⟩
  icases members_agree _ _ _ $$ Hm Hm' with %hjs
  icases ghost_map_lookup $$ HC Hk with %h
  ipureintro
  rw [hjs]
  exact hwf.mem_of_thread j K h

/-- A promise is among the children of its parent, from its record and its parent's children's
record. -/
theorem mem_kids_of_own :
    live S γ tags ⊢ own γ k t p -∗ kids γ p K -∗
      ⌜k ∈ K⌝ ∗ live S γ tags ∗ own γ k t p ∗ kids γ p K := by
  refine wand_intro (wand_intro ((persistent_entails_right ?_).trans (sep_mono_right sep_assoc.1)))
  unfold live core own recordAuth kids kidsAuth
  iintro ⟨⟨⟨%l, -, ⟨%js, %M, %C, %⟨hwf, -⟩, -, HR, HC, -⟩, -⟩, Ho⟩, Hk⟩
  icases ghost_map_lookup $$ HR Ho with %hk
  icases ghost_map_lookup $$ HC Hk with %hp
  ipureintro
  exact hwf.mem_of_get? hk hp

/-- A promise recorded in a live registry is not discharged: the registry holds half of its
assignment. -/
theorem own_discharged_false :
    live S γ tags ⊢ own γ k t p -∗ Obl.discharged k -∗ False := by
  unfold live core own recordAuth
  iintro ⟨%l, -, ⟨%js, %M, %C, -, -, HR, -, -, HA⟩, -⟩ Ho #Hd
  icases ghost_map_lookup $$ HR Ho with %hk
  icases BigSepM.bigSepM_lookup (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (S.layer x.1))) hk $$ HA with ⟨Oa, -⟩
  iapply Obl.assigned_discharged_false $$ Oa Hd

/-! ## The promises -/

section Promises
variable [FullDomain GF]

/-- `promise_create` for formulas of rank `s`. -/
private theorem promise_create_val (t : Tag) (P Q : IPropAt GF s) :
    live S γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (S.layer t) -∗ (P.1 ⊨ₜ S.left t) -∗ (Q.1 ⊨ₜ S.goal t) -∗ P.1 -∗
        |={E}=>m ⌜get? tags k = none⌝ ∗ live S γ (insert tags k t) ∗ kids γ p (K.insert k) ∗
          own γ k t p ∗ kids γ (.obl k) ∅ ∗ promisePers S k t P Q := by
  unfold live core promisePers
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
    · iapply BigSepL.bigSepL_snoc.2
      iframe HB
      iexists P, Q
      iexact U
  · iexact U

/-- A promise with tag `t` and the formulas `P`, `Q` of ranks at most `s` made below the node `p`
by its children's record: the model's children predicate of `p` out, for `Obl.new`, and back with
the new obligation `k`, which becomes the promise and was not registered before. -/
theorem promise_create (t : Tag) (P Q : IProp GF) {r r' : GF.I} [HasRank P r] [HasRank Q r']
    (hr : r ≤ s) (hr' : r' ≤ s) :
    live S γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (S.layer t) -∗ (P ⊨ₜ S.left t) -∗ (Q ⊨ₜ S.goal t) -∗ P -∗
        |={E}=>m ⌜get? tags k = none⌝ ∗ live S γ (insert tags k t) ∗ kids γ p (K.insert k) ∗
          own γ k t p ∗ kids γ (.obl k) ∅ ∗
          promisePers S k t ⟨P, HasRank.fits_of_le hr⟩ ⟨Q, HasRank.fits_of_le hr'⟩ := by
  iintro Ho Hk
  icases promise_create_val (E := E) t ⟨P, HasRank.fits_of_le hr⟩ ⟨Q, HasRank.fits_of_le hr'⟩
    $$ Ho Hk with ⟨Kp, Hcr⟩
  iframe Kp
  iintro %k Kp Kk Oa #W #HG₁ #HG₂ HP
  iapply Hcr $$ %k Kp Kk Oa W [] [] HP
  · iapply guar_val ⟨P, HasRank.fits_of_le hr⟩ rfl hr $$ HG₁
  · iapply guar_val ⟨Q, HasRank.fits_of_le hr'⟩ rfl hr' $$ HG₂

/-- A promise with tag `t`, the left formula `True` and the right formula `Q`, for a tag whose
left reading `True` guarantees: `promise_create` without the left formula and its guarantee. -/
theorem promise_create_true (t : Tag) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] (hr' : r' ≤ s)
    (hleft : ⊢@{IProp GF} iprop(True) ⊨ₜ S.left t) :
    live S γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (S.layer t) -∗ (Q ⊨ₜ S.goal t) -∗
        |={E}=>m ⌜get? tags k = none⌝ ∗ live S γ (insert tags k t) ∗ kids γ p (K.insert k) ∗
          own γ k t p ∗ kids γ (.obl k) ∅ ∗
          promisePers S k t ⟨iprop(True), HasRank.fits_of_le (Rank.zero_le s)⟩
            ⟨Q, HasRank.fits_of_le hr'⟩ := by
  iintro Ho Hk
  icases promise_create (E := E) t iprop(True) Q (Rank.zero_le s) hr' $$ Ho Hk with ⟨Kp, Hcr⟩
  iframe Kp
  iintro %k Kp Kk Oa #W HG
  iapply Hcr $$ %k Kp Kk Oa W [] HG []
  · iapply hleft
  · itrivial

omit [FullDomain GF] in
/-- A leaf promise taken out by its records: the registry's half of its assignment and the
model's children predicates of the promise and of its parent out, and the registry without the
promise back once its parent's predicate has lost it. -/
private theorem leaf_acc :
    live S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K ==∗
      ⌜k ∈ K⌝ ∗ Obl.assigned k (Qp.half 1) ∗ Par.kids p K ∗ oblKids k ∅ ∗
        (Par.kids p (K.erase k) -∗ live S γ (delete tags k) ∗ kids γ p (K.erase k)) := by
  unfold live core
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

/-- The discharge of a leaf promise with a resource `R` of rank at most `s` that guarantees its
goal's reading, at once: its records go, `R` is given back, and its left formula is dropped. -/
theorem promise_discharge_drop [HasRank R r] (hN : ↑(S.oblN.@k) ⊆ E) (hR : r ≤ s) :
    live S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ (R ⊨ₜ S.goal t) -∗ R -∗
      |={E}=>m live S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k := by
  iintro Ho Hown Hkk Hk #U #HG HX
  imod leaf_acc $$ Ho Hown Hkk Hk with ⟨%hkK, Oa, Kp, Kk, Hclose⟩
  unfold promisePers
  imod untilIGuarPers_discharge_drop p K hN hkK hR $$ U Oa Kp Kk HG HX with ⟨HX, Kp, #D⟩
  icases Hclose $$ Kp with ⟨Ho, Hk⟩
  imodintro
  iframe Ho Hk HX D

/-- The discharge of a leaf promise in the shape of a step: its left formula, and then, with a
resource `R` of rank at most `s` that guarantees its goal's reading, its records go and `R` is
given back. -/
theorem promise_discharge [HasRank R r] (hN : ↑(S.oblN.@k) ⊆ E) (hR : r ≤ s) :
    live S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ (R ⊨ₜ S.goal t) -∗
      |={E, E \ ↑(S.oblN.@k)}=> (P.1 ∗ (R -∗ ∀ E' : CoPset, |={E'}=>m |={E \ ↑(S.oblN.@k), E}=>
        (live S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k))) := by
  iintro Ho Hown Hkk Hk #U #HG
  imod leaf_acc $$ Ho Hown Hkk Hk with ⟨%hkK, Oa, Kp, Kk, Hclose⟩
  unfold promisePers
  imod untilIGuarPers_discharge hN hR $$ U Oa HG with H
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
theorem promise_discharge_mupd [HasRank R r] (hN : ↑(S.oblN.@k) ⊆ E) (hR : r ≤ s) :
    live S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ (R ⊨ₜ S.goal t) -∗
      |={E, E \ ↑(S.oblN.@k)}=> (P.1 ∗ (R -∗ |={E \ ↑(S.oblN.@k), E}=>m
        (live S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k))) := by
  iintro Ho Hown Hkk Hk #U #HG
  imod promise_discharge hN hR $$ Ho Hown Hkk Hk U HG with H
  imodintro
  icases H with ⟨HP, Hdis⟩
  iframe HP
  iintro HX
  iapply mupd_fupd_right
  iapply Hdis $$ HX

/-- Reading the left formula of a promise: the formula and the closing. -/
theorem promise_acc (hN : ↑(S.oblN.@k) ⊆ E) :
    live S γ tags ⊢ own γ k t p -∗ promisePers S k t P Q -∗
      |={E, E \ ↑(S.oblN.@k)}=> live S γ tags ∗ own γ k t p ∗
        (P.1 ∗ (P.1 ={E \ ↑(S.oblN.@k), E}=∗ True)) := by
  unfold live core promisePers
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

end Promises

/-- The move of promise `k` from the node `p₁` to the node `p₂` by their children's records:
the model's children predicates of both out, for `Obl.move`, and back changed. -/
theorem promise_move :
    live S γ tags ⊢ own γ k t p₁ -∗ kids γ p₁ K₁ -∗ kids γ p₂ K₂ -∗
      ⌜k ∈ K₁⌝ ∗ Par.kids p₁ K₁ ∗ Par.kids p₂ K₂ ∗
      (Par.kids p₁ (K₁.erase k) -∗ Par.kids p₂ (K₂.insert k) ==∗
        live S γ tags ∗ own γ k t p₂ ∗ kids γ p₁ (K₁.erase k) ∗ kids γ p₂ (K₂.insert k)) := by
  unfold live core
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
    live S γ tags ⊢ members γ js -∗ thActive j -∗ thKids j ∅ ==∗
      live S γ tags ∗ members γ (js ++ [j]) ∗ kids γ (.thread j) ∅ := by
  unfold live core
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
    live S γ tags ⊢ members γ js -∗ kids γ (.thread j) ∅ ==∗
      live S γ tags ∗ members γ (js.filter (· ≠ j)) ∗ thActive j ∗ thKids j ∅ := by
  unfold live core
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

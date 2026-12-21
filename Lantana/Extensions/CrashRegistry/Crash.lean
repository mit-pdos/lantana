/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Extensions.CrashRegistry.Basic
public import Lantana.Prelude.BigOp

/-! # The crash registry: the crash of a group

The killer holds the record of the members and empties the registry in its crashing step: the
members' nodes and the promises come out of the live registry, the whole forest is discharged with
the killer's fact, and the emptied nodes are handed in. Around a lifted step, `crash_open` runs
before the step and `crash_close_si` or `crash_close` in its tail, at a knowledge `G` of the level.
See `docs/crash-registry.md`, §7.

## Main statements
`crash_acc`, `crash`, `crash_nodes`, `crashing`, `crash_open`, `crash_close_si`, `crash_close` -/

@[expose] public noncomputable section

namespace Lantana
namespace CrashRegistry

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex Formula
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {Tag : Type}

/-- A big separating conjunction over the keys of the records is one over the keys of their
tags. -/
theorem bigSepM_tagsOf {PROP : Type _} [BI PROP] {R : OblMap (Tag × Parent)}
    (Φ : OblId → PROP) : ([∗map] k ↦ _x ∈ R, Φ k) ⊣⊢ [∗map] k ↦ _t ∈ tagsOf R, Φ k := by
  have h : (FiniteMap.dom_set R : OblIds) = FiniteMap.dom_set (tagsOf R) :=
    Std.ExtTreeSet.ext_mem fun {k} => by
      rw [LawfulFiniteMap.mem_dom_set, LawfulFiniteMap.mem_dom_set, get?_tagsOf, Option.isSome_map]
  refine (BigSepM.bigSepM_dom (S := OblIds)).trans ?_
  rw [h]
  exact (BigSepM.bigSepM_dom (S := OblIds)).symm

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {L : Level S A B GF r} {s : Ordinal.{0}}
  {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El] {Y : Spec L Tag s}
  {γ : Names} {G : L.Know} {E : NSet Name} {tags : OblMap Tag} {js : List ThreadId}
  {R : OblMap (Tag × Parent)} {C : ParentMap OblIds} {l : List (OblId × Tag)}

/-! ## The forest of a group -/

/-- The hand-in: the members' emptied nodes cover the threads the step crashes. -/
theorem crash_nodes {tc : Nat} {φ : ThreadId → Prop} (hwf : Wf js R C l)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j ∅) ⊢@{iProp B GF} Th.nodes tc φ := by
  let p : ThreadId → Bool := fun j => decide (j < tc)
  have hmem : ∀ j, j ∈ (nodeThreads C).filter p ↔ j < tc ∧ j ∈ nodeThreads C := fun j => by
    simp only [p, List.mem_filter, decide_eq_true_eq]
    exact And.comm
  refine (BigSepL.bigSepL_submseteq (Φ := fun j => iprop(thActive j ∗ thKids j ∅))
    (List.filter_append_perm p (nodeThreads C))).trans ?_
  refine (Th.nodes_list tc (φ := fun j => j ∈ nodeThreads C)
    (nodeThreads_nodup.filter p) hmem).1.trans ?_
  refine BigSepL.bigSepL_mono fun {_ j} hj => ?_
  have hlt : j < tc := List.mem_range.1 (List.mem_of_getElem? hj)
  iintro H %h
  iapply H
  ipureintro
  exact hwf.mem_nodeThreads.2 (hφ j hlt h)

/-- After the crashing step, in one model update: the forest is discharged with the killer's
fact `X`, which guarantees every goal at the level of the promises and is given back; the left
sides of the promises are dropped. -/
theorem crash {X : iProp B GF} (hwf : Wf js R C l) (hE : ↑Y.oblN ⊆ E)
    (hX : ∀ t, ⊢ L.guarAt G s X (Y.goal t)) :
    ([∗list] j ∈ nodeThreads C, thKids j (kidsOf C (.thread j))) ⊢
      ([∗map] k ↦ _x ∈ R, Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k))) -∗
      ([∗map] k ↦ x ∈ R, ∃ P, promisePers Y k x.1 P) -∗ X -∗
      L.mupdAt G E E iprop(X ∗ ([∗list] j ∈ nodeThreads C, thKids j ∅) ∗
        [∗map] k ↦ _x ∈ R, Obl.discharged k) := by
  iintro Hjs HA HB HX
  icases bigSepM_skolem (iprop(True) : iProp B GF) R _ $$ HB with ⟨%f, HB⟩
  imod untilIGuarPers_discharge_forest_threads_exists (N₀ := Y.oblN) (S := promises R)
    (P := fun k => lift r (repr r (f k))) (s := s)
    (G₁ := fun k => (get? R k).elim ⌜True⌝ₜ fun x => Y.left x.1)
    (G₂ := fun k => (get? R k).elim ⌜True⌝ₜ fun x => Y.goal x.1) hE (nodeThreads C)
    (fun j => kidsOf C (.thread j)) (fun k => kidsOf C (.obl k)) hwf.thread_kids_subset
    hwf.obl_kids_subset hwf.covered $$ Hjs [HA HB] HX with ⟨HX, Hjs, HD⟩
  · unfold promises
    iapply (BigSepM.bigSepM_dom (S := OblIds) (Φ := fun k =>
      iprop(L.guarAt G s X ((get? R k).elim ⌜True⌝ₜ fun x => Y.goal x.1) ∗
        Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k)) ∗
        ∃ c : Label Ordinal.{2} B GF (Form S A),
          ⌜RankIn c.1 L.bound ∧ L.dec G c = Obl.content k (lift r (repr r (f k)))
            (untilDischarged s k ((get? R k).elim ⌜True⌝ₜ fun x => Y.goal x.1))⌝ ∗
          untilIGuarPers s (Y.oblN.@k) k c ((get? R k).elim ⌜True⌝ₜ fun x => Y.left x.1)
            ((get? R k).elim ⌜True⌝ₜ fun x => Y.goal x.1)))).1
    ihave HAB := (BiEntails.of_eq (BigSepM.bigSepM_sep_eq (m := R)
      (Φ := fun k _ => iprop(Obl.assigned (B := B) (GF := GF) k (Qp.half 1) ∗
        Par.kids (B := B) (GF := GF) (.obl k) (kidsOf C (.obl k))))
      (Ψ := fun k x => promisePers Y k x.1 (f k)))).2 $$ [HA HB]
    · iframe HA HB
    iapply BigSepM.bigSepM_mono ?_ $$ HAB
    intro k x hx
    simp only [hx, Option.elim]
    rw [promisePers, Level.untilIPersAs_eq]
    iintro ⟨⟨Oa, Kk⟩, %-, #U⟩
    iframe Oa Kk
    isplitr
    · iapply hX x.1
    iexists ⟨r, (L.untilContentAs s k (leftCode L (f k)) (Y.goal x.1)).form⟩
    iframe U
    ipureintro
    exact ⟨inferInstance, L.untilContentAs_dec s k (leftCode L (f k)) (Y.goal x.1) G⟩
  imodintro
  iframe HX Hjs
  unfold promises
  iapply (BigSepM.bigSepM_dom (S := OblIds)
    (Φ := fun k => Obl.discharged (B := B) (GF := GF) k)).2 $$ HD

section Records
variable [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Tag × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) B]

/-- Before the crashing step: the nodes of the members, the registry's halves of the promises'
assignments with their children, and the promises' persistent parts. -/
theorem crash_acc :
    live Y γ tags ⊢ members γ js -∗
      ∃ (R : OblMap (Tag × Parent)) (C : ParentMap OblIds) (l : List (OblId × Tag)),
        ⌜Wf js R C l ∧ tagsOf R = tags⌝ ∗
        ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j (kidsOf C (.thread j))) ∗
        ([∗map] k ↦ _x ∈ R, Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k))) ∗
        ([∗map] k ↦ x ∈ R, ∃ P, promisePers Y k x.1 P) := by
  unfold live core
  iintro ⟨%l, -, ⟨%js', %R, %C, %⟨hwf, htags⟩, Hm, -, -, HN, HR⟩, #HB⟩ Hm'
  icases members_agree γ js' js $$ Hm Hm' with %rfl
  icases nodes_split hwf $$ HN with ⟨Hth, HK⟩
  iexists R, C, l
  iframe Hth
  isplitr
  · ipureintro
    exact ⟨hwf, htags⟩
  isplitl [HR HK]
  · iapply (BiEntails.of_eq (BigSepM.bigSepM_sep_eq (m := R)
      (Φ := fun k _ => Obl.assigned (B := B) (GF := GF) k (Qp.half 1))
      (Ψ := fun k _ => Par.kids (B := B) (GF := GF) (.obl k) (kidsOf C (.obl k))))).2
    iframe HK
    iapply BigSepM.bigSepM_mono_of_forall (fun {_ _} => sep_elim_left) $$ HR
  iapply BigSepM.bigSepM_forall_elim
  iintro %k %x %hx
  iapply (exists_promisePers Y k x.1).1
  iapply BigSepL.bigSepL_mem (Φ := fun x : OblId × Tag => iprop(∃ y : Carrier B GF r,
    promisePers Y x.1 x.2 (lift r y))) (hwf.mem_log k x.1 x.2 hx) $$ HB

/-! ## The crash on a step -/

variable (Y) in
/-- What the crash of a live group takes after the crashing step, the registry having been
opened at the knowledge `G` from the mask `E`: the bookkeeping, the members' nodes, the promises'
halves and persistent parts, and the two closings. -/
def crashing (G : L.Know) (E : NSet Name) (js : List ThreadId) (tags : OblMap Tag) :
    iProp B GF :=
  iprop(∃ (R : OblMap (Tag × Parent)) (C : ParentMap OblIds) (l : List (OblId × Tag)),
    ⌜Wf js R C l ∧ tagsOf R = tags⌝ ∗
    ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j (kidsOf C (.thread j))) ∗
    ([∗map] k ↦ _x ∈ R, Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k))) ∗
    ([∗map] k ↦ x ∈ R, ∃ P, promisePers Y k x.1 P) ∗
    L.fupdAt G ∅ (E \ ↑Y.regN) emp ∗ (Y.dead.pred G -∗ L.fupdAt G (E \ ↑Y.regN) E emp))

end Records

section Open
variable [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Tag × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) B]
  {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))] [FragmentIn handles.{3} S] [Handles L]
  {Y : Spec L Tag s}

/-- Before the crashing step: the registry opened and the mask brought down to empty; either the
group is dead, with the closing of the mask, or the link at the registered tags is handed out
with what the crash takes after the step. -/
theorem crash_open (hN : ↑Y.N ⊆ E) :
    registry Y γ ⊢ members γ js -∗ L.fupdAt G E ∅
      iprop((Y.dead.pred G ∗ L.fupdAt G ∅ E emp) ∨
        ∃ tags, (Y.link tags).pred G ∗ crashing Y G E js tags) := by
  iintro #Hr Hm
  imod registry_acc (Y.regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hcl₀
  icases H with (⟨%tags, Ho, Hl⟩ | #HD)
  · icases crash_acc $$ Ho Hm with ⟨%R, %C, %l, %h, Hth, HA, HB⟩
    iright
    iexists tags
    iframe Hl
    unfold crashing
    iexists R, C, l
    iframe Hth HA HB Hcl₀
    isplitr
    · ipureintro
      exact h
    iintro #HD
    iapply Hclose
    iright
    iexact HD
  · ileft
    iframe HD
    imod Hcl₀ with -
    iapply Hclose
    iright
    iexact HD

end Open

/-- The whole tail of a crashing step, at the empty mask: the registry is closed dead, the
machine's closing returns `P` (its state interpretation), the forest is discharged with the
killer's fact `X`, which guarantees every goal at the level of the promises, and the members'
nodes are handed in. -/
theorem crash_close_si {X P W Q : iProp B GF} {E₁ E' : NSet Name} {tc : Nat}
    {φ : ThreadId → Prop} (hE₁ : ↑Y.oblN ⊆ E₁) (hX : ∀ t, ⊢ L.guarAt G s X (Y.goal t))
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing Y G E js tags ⊢ X -∗ Y.dead.pred G -∗
      L.fupdAt G E E₁ iprop(P ∗
        (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ L.mupdAt G E₁ E' Q)) -∗
      L.fupdAt G ∅ ∅ iprop(P ∗ L.mupdAt G ∅ ∅ iprop(Th.nodes tc φ ∗ (W -∗ L.mupdAt G ∅ E' Q))) := by
  unfold crashing
  iintro ⟨%R, %C, %l, %⟨hwf, htags⟩, Hth, HA, HB, Hcl₀, Hcl⟩ HX #HD Hk
  subst htags
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hth with ⟨Ha, Hth⟩
  imod Hcl₀ with -
  imod Hcl $$ HD with -
  imod Hk with ⟨HP, Hk⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hcl₁
  iframe HP
  iapply mupd_fupd_acc (E₂ := E₁) (E₃ := E₁)
  imod Hcl₁ with -
  imodintro
  imod crash hwf hE₁ hX $$ Hth HA HB HX with ⟨HX, Hth, #HDs⟩
  iapply mupd_intro
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hcl₂
  isplitl [Ha Hth]
  · iapply crash_nodes hwf hφ
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe Ha Hth
  iintro HW
  imod Hcl₂ with -
  iapply Hk $$ HX [] HW
  iapply (bigSepM_tagsOf (R := R) (fun k => Obl.discharged (B := B) (GF := GF) k)).1 $$ HDs

/-- The model update of the tail of a crashing step, at the empty mask, without the machine's
closing of `crash_close_si`: the forest is discharged with the killer's fact `X` and the members'
nodes are handed in. -/
theorem crash_close {X W Q : iProp B GF} {E' : NSet Name} {tc : Nat} {φ : ThreadId → Prop}
    (hN : ↑Y.N ⊆ E) (hX : ∀ t, ⊢ L.guarAt G s X (Y.goal t))
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing Y G E js tags ⊢ X -∗ Y.dead.pred G -∗
      (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ L.mupdAt G E E' Q) -∗
      L.mupdAt G ∅ ∅ iprop(Th.nodes tc φ ∗ (W -∗ L.mupdAt G ∅ E' Q)) := by
  iintro Hc HX HD Hk
  imod crash_close_si (P := iprop(emp)) (E₁ := E)
    (fun i hi => hN i (nclose_subset Y.N "obl" i hi)) hX hφ $$ Hc HX HD [Hk] with ⟨-, H⟩
  · iframe Hk
  iexact H

end CrashRegistry
end Lantana

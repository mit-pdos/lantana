/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.TemporalRules
public import Lantana.ProgramLogic.Obligations.ForestRules

/-! # The rules of sets and forests of untils

A finite set of untils opened at once, from the tokens held in full or from their persistent
parts and the users' halves, with one closing for all; and a forest of them discharged in one
model update, with one resource that implies the right formula of each. The namespaces of the
set are pairwise disjoint, or the namespaces `N₀.@k` below one namespace `N₀`; the contents of
the set share their level. As in `Lantana/ProgramLogic/TemporalRules.lean`, the rules hold under
any bound `β` at any decoder `d`, given the labels of the contents in the bound and the equations
of the decoder at them. See `docs/adequacy.md`, §4.

## Main statements
`untilIGuar_acc_assigned_set`, `untilIGuar_record_discharged_set`,
`untilIGuar_discharge_opened_forest`, `untilIGuarPers_acc_assigned_set_ndot`,
`untilIGuarPers_discharge_forest_threads` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Iris.Std.LawfulSet BigSepS
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {E E' : NSet Name} {S : OblIds}

/-- The masks of the namespaces `N₀.@k` below `N₀`, opened from `E` to `E \ ↑N₀`. -/
theorem ndot_masks {N₀ : Namespace} (hN : ↑N₀ ⊆ E) :
    E \ ↑N₀ ⊆ E ∧ (∀ k : OblId, (↑(N₀.@k) : NSet Name) ⊆ E \ (E \ ↑N₀)) ∧
      ∀ k k' : OblId, k ≠ k' → (↑(N₀.@k) : NSet Name) ## ↑(N₀.@k') :=
  ⟨diff_subset_left, fun k p hp => mem_diff.2 ⟨hN p (nclose_subset N₀ k p hp),
    fun h => (mem_diff.1 h).2 (nclose_subset N₀ k p hp)⟩,
    fun _ _ hkk' => NoStepIndex.ndot_ne_disjoint N₀ hkk'⟩

/-! ## Opening a set of untils -/

section Open

variable {N : OblId → Namespace} {P Q : OblId → iProp B GF}

/-- Opening the invariants of a finite set of untils held in full, whose namespaces are pairwise
disjoint and outside `E'`, with one closing for all. -/
theorem untilIGuar_acc_assigned_set {s : Ordinal.{0}} {c : OblId → Label Ordinal.{2} B GF U}
    [∀ k, RankIn (c k).1 β] {T₁ T₂ : OblId → TrProp (EventCfg Expr State Event)}
    (hc : ∀ k, d (c k) = Obl.content k (P k) (untilDischarged s k (T₂ k))) (hE' : E' ⊆ E)
    (hN : ∀ k, k ∈ S → ↑(N k) ⊆ E \ E')
    (hdisj : ∀ k k', k ∈ S → k' ∈ S → k ≠ k' → (↑(N k) : NSet Name) ## ↑(N k')) :
    ([∗set] k ∈ S, untilIGuar s (N k) k 1 (c k) (T₁ k) (T₂ k)) ⊢ fupd β d E E'
      iprop(([∗set] k ∈ S, Obl.assigned k 1 ∗ P k) ∗
        (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (T₂ k))) -∗ fupd β d E' E
          iprop([∗set] k ∈ S, Obl.assigned k (Qp.half 1) -∗
            untilIGuar s (N k) k 1 (c k) (T₁ k) (T₂ k)))) := by
  induction S using Iris.Std.FiniteSet.set_ind generalizing E with
  | hemp =>
    iintro -
    iapply fupd_mask_intro hE'
    iintro Hclose
    isplitr
    · iapply bigSepS_empty.2
      iempintro
    · iintro -
      imod Hclose with -
      imodintro
      iapply bigSepS_empty.2
      iempintro
  | hadd x S' hx ih =>
    have hNx' := hN x (mem_insert.2 (.inl rfl))
    have hNx : ↑(N x) ⊆ E := fun p hp => (mem_diff.1 (hNx' p hp)).1
    have hE'x : E' ⊆ E \ ↑(N x) := fun p hp =>
      mem_diff.2 ⟨hE' p hp, fun hpN => (mem_diff.1 (hNx' p hpN)).2 hp⟩
    have hNS' : ∀ k, k ∈ S' → ↑(N k) ⊆ (E \ ↑(N x)) \ E' := fun k hk p hp => by
      have hkx : k ≠ x := fun h => hx (h ▸ hk)
      have hp' := mem_diff.1 (hN k (mem_insert_of_mem hk) p hp)
      exact mem_diff.2 ⟨mem_diff.2 ⟨hp'.1, fun hpN =>
        hdisj k x (mem_insert_of_mem hk) (mem_insert.2 (.inl rfl)) hkx p ⟨hp, hpN⟩⟩, hp'.2⟩
    have hdisjS' : ∀ k k', k ∈ S' → k' ∈ S' → k ≠ k' → (↑(N k) : NSet Name) ## ↑(N k') :=
      fun k k' hk hk' => hdisj k k' (mem_insert_of_mem hk) (mem_insert_of_mem hk')
    iintro Us
    icases (bigSepS_insert hx).1 $$ Us with ⟨U, Us⟩
    imod untilIGuar_acc_assigned (hc x) hNx $$ U with ⟨H₁, ACC⟩
    imod ih hE'x hNS' hdisjS' $$ Us with ⟨H, ACCs⟩
    imodintro
    isplitl [H₁ H]
    · iapply (bigSepS_insert hx).2
      iframe H₁ H
    · iintro Vs
      icases (bigSepS_insert hx).1 $$ Vs with ⟨V, Vs⟩
      imod ACCs $$ Vs with Ws
      imod ACC $$ V with W
      imodintro
      iapply (bigSepS_insert hx).2
      iframe W Ws

/-- The opening of a set of untils whose namespaces `N₀.@k` lie below `N₀`. -/
theorem untilIGuar_acc_assigned_set_ndot {s : Ordinal.{0}} {c : OblId → Label Ordinal.{2} B GF U}
    [∀ k, RankIn (c k).1 β] {T₁ T₂ : OblId → TrProp (EventCfg Expr State Event)}
    (hc : ∀ k, d (c k) = Obl.content k (P k) (untilDischarged s k (T₂ k))) {N₀ : Namespace}
    (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ S, untilIGuar s (N₀.@k) k 1 (c k) (T₁ k) (T₂ k)) ⊢ fupd β d E (E \ ↑N₀)
      iprop(([∗set] k ∈ S, Obl.assigned k 1 ∗ P k) ∗
        (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (T₂ k))) -∗
          fupd β d (E \ ↑N₀) E iprop([∗set] k ∈ S, Obl.assigned k (Qp.half 1) -∗
            untilIGuar s (N₀.@k) k 1 (c k) (T₁ k) (T₂ k)))) :=
  have ⟨hE', hNk, hdisj⟩ := ndot_masks hN
  untilIGuar_acc_assigned_set hc hE' (fun k _ => hNk k) fun k k' _ _ => hdisj k k'

/-- Opening the invariants of a finite set of untils, whose namespaces are pairwise disjoint and
outside `E'`, from their persistent parts, each with a label of its content, and the users'
halves: the whole assignments, the left formulas dropped, and one closing for all. -/
theorem untilIGuarPers_acc_assigned_set_exists {s : Ordinal.{0}}
    {T₁ T₂ : OblId → TrProp (EventCfg Expr State Event)} (hE' : E' ⊆ E)
    (hN : ∀ k, k ∈ S → ↑(N k) ⊆ E \ E')
    (hdisj : ∀ k k', k ∈ S → k' ∈ S → k ≠ k' → (↑(N k) : NSet Name) ## ↑(N k')) :
    ([∗set] k ∈ S, Obl.assigned k (Qp.half 1) ∗ ∃ c : Label Ordinal.{2} B GF U,
      ⌜RankIn c.1 β ∧ d c = Obl.content k (P k) (untilDischarged s k (T₂ k))⌝ ∗
        untilIGuarPers s (N k) k c (T₁ k) (T₂ k)) ⊢ fupd β d E E'
      iprop(([∗set] k ∈ S, Obl.assigned k 1) ∗
        (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (T₂ k))) -∗
          fupd β d E' E emp)) := by
  induction S using Iris.Std.FiniteSet.set_ind generalizing E with
  | hemp =>
    iintro -
    iapply fupd_mask_intro hE'
    iintro Hclose
    isplitr
    · iapply bigSepS_empty.2
      iempintro
    · iintro -
      iexact Hclose
  | hadd x S' hx ih =>
    have hNx' := hN x (mem_insert.2 (.inl rfl))
    have hNx : ↑(N x) ⊆ E := fun p hp => (mem_diff.1 (hNx' p hp)).1
    have hE'x : E' ⊆ E \ ↑(N x) := fun p hp =>
      mem_diff.2 ⟨hE' p hp, fun hpN => (mem_diff.1 (hNx' p hpN)).2 hp⟩
    have hNS' : ∀ k, k ∈ S' → ↑(N k) ⊆ (E \ ↑(N x)) \ E' := fun k hk p hp => by
      have hkx : k ≠ x := fun h => hx (h ▸ hk)
      have hp' := mem_diff.1 (hN k (mem_insert_of_mem hk) p hp)
      exact mem_diff.2 ⟨mem_diff.2 ⟨hp'.1, fun hpN =>
        hdisj k x (mem_insert_of_mem hk) (mem_insert.2 (.inl rfl)) hkx p ⟨hp, hpN⟩⟩, hp'.2⟩
    have hdisjS' : ∀ k k', k ∈ S' → k' ∈ S' → k ≠ k' → (↑(N k) : NSet Name) ## ↑(N k') :=
      fun k k' hk hk' => hdisj k k' (mem_insert_of_mem hk) (mem_insert_of_mem hk')
    iintro Us
    icases (bigSepS_insert hx).1 $$ Us with ⟨⟨Oa, %c, %⟨hr, hc⟩, #U⟩, Us⟩
    haveI := hr
    imod untilIGuarPers_acc_assigned hc hNx $$ U Oa with ⟨⟨Oa₂, -⟩, Oa, Hclose⟩
    imod ih hE'x hNS' hdisjS' $$ Us with ⟨H, ACCs⟩
    imodintro
    isplitl [Oa Oa₂ H]
    · iapply (bigSepS_insert hx).2
      iframe H
      iapply (Obl.assigned_halves x).2
      iframe Oa Oa₂
    · iintro Vs
      icases (bigSepS_insert hx).1 $$ Vs with ⟨V, Vs⟩
      imod ACCs $$ Vs with -
      iapply Hclose $$ V

/-- `untilIGuarPers_acc_assigned_set_exists` for namespaces `N₀.@k` below `N₀`. -/
theorem untilIGuarPers_acc_assigned_set_ndot_exists {N₀ : Namespace} {s : Ordinal.{0}}
    {T₁ T₂ : OblId → TrProp (EventCfg Expr State Event)} (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ S, Obl.assigned k (Qp.half 1) ∗ ∃ c : Label Ordinal.{2} B GF U,
      ⌜RankIn c.1 β ∧ d c = Obl.content k (P k) (untilDischarged s k (T₂ k))⌝ ∗
        untilIGuarPers s (N₀.@k) k c (T₁ k) (T₂ k)) ⊢ fupd β d E (E \ ↑N₀)
      iprop(([∗set] k ∈ S, Obl.assigned k 1) ∗
        (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (T₂ k))) -∗
          fupd β d (E \ ↑N₀) E emp)) :=
  have ⟨hE', hNk, hdisj⟩ := ndot_masks hN
  untilIGuarPers_acc_assigned_set_exists hE' (fun k _ => hNk k) fun k k' _ _ => hdisj k k'

/-- Opening the invariants of a finite set of untils whose namespaces `N₀.@k` lie below `N₀`,
from their persistent parts and the users' halves: the whole assignments, the left formulas
dropped, and one closing for all. -/
theorem untilIGuarPers_acc_assigned_set_ndot {N₀ : Namespace} {s : Ordinal.{0}}
    {c : OblId → Label Ordinal.{2} B GF U} [∀ k, RankIn (c k).1 β]
    {T₁ T₂ : OblId → TrProp (EventCfg Expr State Event)}
    (hc : ∀ k, d (c k) = Obl.content k (P k) (untilDischarged s k (T₂ k))) (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ S, Obl.assigned k (Qp.half 1) ∗
      untilIGuarPers s (N₀.@k) k (c k) (T₁ k) (T₂ k)) ⊢ fupd β d E (E \ ↑N₀)
      iprop(([∗set] k ∈ S, Obl.assigned k 1) ∗
        (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (T₂ k))) -∗
          fupd β d (E \ ↑N₀) E emp)) := by
  iintro Us
  iapply untilIGuarPers_acc_assigned_set_ndot_exists (P := P) (T₁ := T₁) (T₂ := T₂) hN
  iapply bigSepS_mono_of_forall ?_ $$ Us
  intro k
  iintro ⟨Oa, #U⟩
  iframe Oa
  iexists c k
  iframe U
  ipureintro
  exact ⟨inferInstance, hc k⟩

end Open

/-! ## Discharging a forest of untils -/

section Update

variable [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {N : OblId → Namespace} {P Q : OblId → iProp B GF}

/-- The records of the right formulas of a set of discharged obligations, from one resource `X`,
given back, that implies each of them by its own wand (`OblIds.bigSepS_wand_intro` builds the
wands from a lemma). -/
theorem untilIGuar_record_discharged_set {s : Ordinal.{0}}
    {T₂ : OblId → TrProp (EventCfg Expr State Event)} (E : NSet Name) {X : iProp B GF} :
    ([∗set] k ∈ S, guarAt β d s (Q k) (T₂ k) ∗ Obl.discharged k ∗ (X -∗ Q k)) ⊢ X -∗
      mupd β d E E iprop(X ∗ [∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (T₂ k))) := by
  induction S using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    iintro - HX
    imodintro
    iframe HX
    iapply bigSepS_empty.2
    iempintro
  | hadd x S' hx ih =>
    iintro Hs HX
    icases (bigSepS_insert hx).1 $$ Hs with ⟨⟨#HT₂, #D, HXQ⟩, Hs⟩
    ihave #HT : guarAt β d s iprop(X ∗ (X -∗ Q x)) (T₂ x) $$ []
    · iapply guarAt_mono (P := Q x) $$ [] HT₂
      iintro !> ⟨HX, HXQ⟩
      iapply HXQ $$ HX
    imod untilIGuar_record_discharged E $$ HT D [HX HXQ] with ⟨⟨HX, -⟩, #R⟩
    · iframe HX HXQ
    imod ih $$ Hs HX with ⟨HX, Vs⟩
    imodintro
    iframe HX
    iapply (bigSepS_insert hx).2
    iframe Vs
    iapply (Obl.variant_unfold x (P x) _).2
    iright
    iframe D R

/-- The discharge of a forest of untils whose invariants are open, in one model update at any
mask, with one resource `X`, given back, that implies each right formula by its own wand. -/
theorem untilIGuar_discharge_opened_forest {s : Ordinal.{0}}
    {T₂ : OblId → TrProp (EventCfg Expr State Event)} (E : NSet Name)
    (ps : List Parent) (K : Parent → OblIds) (kids : OblId → OblIds)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : iProp B GF} :
    ([∗list] p ∈ ps, Par.kids p (K p)) ⊢
      ([∗set] k ∈ S, guarAt β d s (Q k) (T₂ k) ∗ Obl.assigned k 1 ∗ oblKids k (kids k) ∗
        (X -∗ Q k)) -∗ X -∗
        mupd β d E E iprop(X ∗ ([∗list] p ∈ ps, Par.kids p (K p \ S)) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k) (untilDischarged s k (T₂ k))) := by
  iintro Hps HS HX
  icases bigSepS_sep.1 $$ HS with ⟨#HT, HS⟩
  icases (bigSepS_mono_of_forall fun _ => sep_assoc.2).trans bigSepS_sep.1 $$ HS with ⟨HS, HXQ⟩
  imod Obl.discharge_forest E ps K S kids hclosed hcovered $$ Hps [HS] with ⟨Hps, #HD⟩
  · iapply bigSepS_mono_of_forall (fun _ => sep_comm.1) $$ HS
  imod untilIGuar_record_discharged_set (P := P) E $$ [HXQ] HX with ⟨HX, HV⟩
  · iapply bigSepS_sep.2
    isplitr
    · iexact HT
    iapply bigSepS_sep.2
    iframe HD HXQ
  imodintro
  iframe HX Hps
  iapply bigSepS_sep.2
  iframe HD HV

/-- The discharge of a forest of untils whose invariants are open, where the parents `ps` end
without children. -/
theorem untilIGuar_discharge_opened_forest_all {s : Ordinal.{0}}
    {T₂ : OblId → TrProp (EventCfg Expr State Event)} (E : NSet Name)
    (ps : List Parent) (K : Parent → OblIds) (kids : OblId → OblIds) (hK : ∀ p, p ∈ ps → K p ⊆ S)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : iProp B GF} :
    ([∗list] p ∈ ps, Par.kids p (K p)) ⊢
      ([∗set] k ∈ S, guarAt β d s (Q k) (T₂ k) ∗ Obl.assigned k 1 ∗ oblKids k (kids k) ∗
        (X -∗ Q k)) -∗ X -∗
        mupd β d E E iprop(X ∗ ([∗list] p ∈ ps, Par.kids p ∅) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k) (untilDischarged s k (T₂ k))) := by
  iintro Hps HS HX
  imod untilIGuar_discharge_opened_forest (P := P) E ps K kids hclosed hcovered
    $$ Hps HS HX with ⟨HX, Hps, HV⟩
  imodintro
  iframe HX HV
  iapply BigSepL.bigSepL_mono ?_ $$ Hps
  intro _ p hp
  have hp' := hK p (List.mem_of_getElem? hp)
  rw [eq_empty_iff.2 fun y hy => (mem_diff.1 hy).2 (hp' y (mem_diff.1 hy).1)]

/-- The discharge of a forest of untils whose invariants are open, below the threads `js`, which
end without children. -/
theorem untilIGuar_discharge_opened_forest_threads {s : Ordinal.{0}}
    {T₂ : OblId → TrProp (EventCfg Expr State Event)}
    (E : NSet Name) (js : List ThreadId) (K : ThreadId → OblIds) (kids : OblId → OblIds)
    (hK : ∀ j, j ∈ js → K j ⊆ S) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ j, j ∈ js ∧ x ∈ K j) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : iProp B GF} :
    ([∗list] j ∈ js, thKids j (K j)) ⊢
      ([∗set] k ∈ S, guarAt β d s (Q k) (T₂ k) ∗ Obl.assigned k 1 ∗ oblKids k (kids k) ∗
        (X -∗ Q k)) -∗ X -∗
        mupd β d E E iprop(X ∗ ([∗list] j ∈ js, thKids j ∅) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k) (untilDischarged s k (T₂ k))) := by
  let K' : Parent → OblIds := fun p => match p with
    | .thread j => K j
    | .obl _ => ∅
  have h := untilIGuar_discharge_opened_forest_all (P := P) (Q := Q) (s := s) (T₂ := T₂) (X := X)
    (β := β) (d := d) E (js.map .thread) K' kids
    (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      exact hK j hj)
    hclosed
    (fun x hx => (hcovered x hx).imp_left fun ⟨j, hj, hxj⟩ =>
      ⟨.thread j, List.mem_map_of_mem hj, hxj⟩)
  rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map] at h
  exact h

/-- The discharge of a forest of untils below the threads `js` from their persistent parts, each
with a label of its content, in one model update; the threads end without children. -/
theorem untilIGuarPers_discharge_forest_threads_exists {N₀ : Namespace} {s : Ordinal.{0}}
    {T₁ T₂ : OblId → TrProp (EventCfg Expr State Event)}
    (hN : ↑N₀ ⊆ E) (js : List ThreadId) (Kj : ThreadId → OblIds) (kids : OblId → OblIds)
    (hK : ∀ j, j ∈ js → Kj j ⊆ S) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ j, j ∈ js ∧ x ∈ Kj j) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : iProp B GF} :
    ([∗list] j ∈ js, thKids j (Kj j)) ⊢
      ([∗set] k ∈ S, guarAt β d s X (T₂ k) ∗ Obl.assigned k (Qp.half 1) ∗ oblKids k (kids k) ∗
        ∃ c : Label Ordinal.{2} B GF U,
          ⌜RankIn c.1 β ∧ d c = Obl.content k (P k) (untilDischarged s k (T₂ k))⌝ ∗
          untilIGuarPers s (N₀.@k) k c (T₁ k) (T₂ k)) -∗ X -∗
      mupd β d E E iprop(X ∗ ([∗list] j ∈ js, thKids j ∅) ∗ [∗set] k ∈ S, Obl.discharged k) := by
  iintro Hjs HS HX
  icases bigSepS_sep.1 $$ HS with ⟨#HT, HS⟩
  icases (bigSepS_mono_of_forall fun _ => sep_assoc.2.trans
    (sep_mono_left sep_comm.1 |>.trans sep_assoc.1)).trans bigSepS_sep.1 $$ HS
    with ⟨HK, HU⟩
  imod untilIGuarPers_acc_assigned_set_ndot_exists hN $$ HU with ⟨HA, Hclose⟩
  imod Obl.discharge_forest_threads (E \ ↑N₀) js Kj S kids hK hclosed hcovered $$ Hjs [HK HA]
    with ⟨Hjs, #HD⟩
  · iapply bigSepS_sep.2
    iframe HK HA
  imod untilIGuar_record_discharged_set (P := P) (Q := fun _ => X) (E \ ↑N₀) $$ [] HX
    with ⟨HX, HV⟩
  · iapply bigSepS_sep.2
    iframe HT
    iapply bigSepS_sep.2
    iframe HD
    iapply OblIds.bigSepS_wand_intro fun _ _ => .rfl
  imod Hclose $$ HV with -
  imodintro
  iframe HX Hjs HD

/-- `untilIGuarPers_discharge_forest_threads_exists` at given labels of the contents. -/
theorem untilIGuarPers_discharge_forest_threads {N₀ : Namespace} {s : Ordinal.{0}}
    {c : OblId → Label Ordinal.{2} B GF U} [∀ k, RankIn (c k).1 β]
    {T₁ T₂ : OblId → TrProp (EventCfg Expr State Event)}
    (hc : ∀ k, d (c k) = Obl.content k (P k) (untilDischarged s k (T₂ k)))
    (hN : ↑N₀ ⊆ E) (js : List ThreadId) (Kj : ThreadId → OblIds) (kids : OblId → OblIds)
    (hK : ∀ j, j ∈ js → Kj j ⊆ S) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ j, j ∈ js ∧ x ∈ Kj j) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : iProp B GF} :
    ([∗list] j ∈ js, thKids j (Kj j)) ⊢
      ([∗set] k ∈ S, guarAt β d s X (T₂ k) ∗ Obl.assigned k (Qp.half 1) ∗ oblKids k (kids k) ∗
        untilIGuarPers s (N₀.@k) k (c k) (T₁ k) (T₂ k)) -∗ X -∗
      mupd β d E E iprop(X ∗ ([∗list] j ∈ js, thKids j ∅) ∗ [∗set] k ∈ S, Obl.discharged k) := by
  iintro Hjs HS HX
  iapply untilIGuarPers_discharge_forest_threads_exists (P := P) (s := s) (T₁ := T₁) (T₂ := T₂)
    hN js Kj kids hK hclosed hcovered $$ Hjs [HS] HX
  iapply bigSepS_mono_of_forall ?_ $$ HS
  intro k
  iintro ⟨#HT, Oa, Kk, #U⟩
  iframe HT Oa Kk
  iexists c k
  iframe U
  ipureintro
  exact ⟨inferInstance, hc k⟩

end Update

end Lantana

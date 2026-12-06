/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Iris.BI
public import Iris.ProofMode
public import Iris.BI.Lib.MonoList
public import Iris.Instances.IProp

/-! # Persistent parts out from under a later

With transfinite step indices a later commutes with neither `∗` nor `∃` (`later_sep` and
`later_exists` need `SIdxFinite`). Two cases hold anyway: a persistent conjunct comes out from
under a later (`later_sep_persistent_right`), and so does an existential whose timeless part
yields a persistent snapshot along which the persistent part is monotone
(`later_exists_timeless_persistent`). The case of the authority of a monotone list, whose
snapshot is its lower bound (`later_exists_auth_own`), opens an invariant whose content is a
timeless part and persistent parts indexed by a growing list without a later credit.
-/

@[expose] public section

namespace Lantana

open Iris Iris.BI Iris.ProofMode

section General
variable {PROP : Type _} [BI PROP] [BIAffine PROP]

/-- A persistent conjunct comes out from under a later. -/
theorem later_sep_persistent_right {P Q : PROP} [Persistent Q] : ▷ (P ∗ Q) ⊢ ▷ P ∗ ▷ Q :=
  (later_mono sep_and).trans (later_and.1.trans persistent_and_sep_mp)

/-- An existential of a timeless part `T a` and a persistent part `B a` comes out from under a
later, the persistent part staying under it, when a persistent snapshot `s a` of the timeless
part makes `B` monotone: `B a'` at the actual witness `a'` gives `B a` at any snapshot. -/
theorem later_exists_timeless_persistent {A : Type _} (T B s : A → PROP)
    [∀ a, Timeless (T a)] [∀ a, Persistent (B a)] [∀ a, Persistent (s a)]
    (hs : ∀ a, T a ⊢ s a) (hmono : ∀ a a', s a ∗ T a' ∗ B a' ⊢ B a) :
    ▷ (∃ a, T a ∗ B a) ⊢ ◇ ∃ a, T a ∗ ▷ B a := by
  refine (and_self.2 : _ ⊢ _ ∧ _).trans ?_
  have hT : ▷ (∃ a, T a ∗ B a) ⊢ ◇ ∃ a, T a :=
    (later_mono (exists_mono fun _ => sep_elim_left)).trans timeless_except0.1
  refine (and_mono hT except0_intro).trans (except0_and.2.trans (except0_mono ?_))
  refine and_exists_right.1.trans (exists_elim fun a => ?_)
  have hB : s a ∧ ▷ (∃ a', T a' ∗ B a') ⊢ ▷ B a := by
    refine (and_mono_left later_intro).trans (later_and.2.trans (later_mono ?_))
    refine and_exists_left.1.trans (exists_elim fun a' => ?_)
    exact persistent_and_sep_mp.trans (hmono a a')
  have h : T a ∧ ▷ (∃ a', T a' ∗ B a') ⊢ T a ∧ ▷ B a :=
    and_intro and_elim_l ((and_mono_left (hs a)).trans hB)
  exact (h.trans persistent_and_sep_mp).trans
    (exists_intro (Ψ := fun a => iprop(T a ∗ ▷ B a)) a)

end General

section MonoList
variable {GF : BundledGFunctors} {α : Type _} [MonoListG GF α]

/-- The authority of a monotone list, a timeless part and persistent parts indexed by the list
come out from under a later, the persistent parts staying under it. -/
theorem later_exists_auth_own (γ : GName) (dq : DFrac) (T : List α → IProp GF)
    (B : α → IProp GF) [∀ l, Timeless (T l)] [∀ x, Persistent (B x)] :
    ▷ (∃ l, MonoList.auth_own γ dq l ∗ T l ∗ [∗list] x ∈ l, B x) ⊢
      ◇ ∃ l, MonoList.auth_own γ dq l ∗ T l ∗ ▷ [∗list] x ∈ l, B x := by
  have h := later_exists_timeless_persistent (A := List α)
    (fun l => iprop(MonoList.auth_own γ dq l ∗ T l)) (fun l => iprop([∗list] x ∈ l, B x))
    (fun l => MonoList.lb_own γ l)
    (fun l => sep_elim_left.trans (wand_entails (MonoList.lb_own_get γ dq l)))
    (fun l l' => by
      iintro ⟨#Hlb, ⟨Ha, -⟩, #HB⟩
      icases MonoList.auth_lb_own_valid γ dq l' l $$ Ha Hlb with %⟨-, ⟨t, rfl⟩⟩
      iapply (BigSepL.bigSepL_append.1.trans sep_elim_left) $$ HB)
  refine (later_mono (exists_mono fun _ => sep_assoc.2)).trans (h.trans (except0_mono ?_))
  exact exists_mono fun _ => sep_assoc.1

end MonoList

end Lantana

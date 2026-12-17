module

public import Iris.ProofMode

/-! # Polarities: a predicate of the knowledge, moved along a polarity

A predicate of the knowledge `P : (C → PROP) → PROP`, in any BI, is a proposition that mentions
claims at the knowledge `G`, such as the meaning of a code; it needs no syntax, no rank and no
program. A polarity (`Polarity`) gives the claims in a positive and in a negative position, and `P`
moves along it (`Moves`) when it goes from `G` to every `G'` related along it, with one rule per
connective. The context of a move is `□ Q`, persistent and affine in every BI, so the rules need
no affinity. A move does not prove `P`, and it replaces a claim as a whole. The rules at a family
of claims are in `ProgramLogic/Knowledge/Replacement.lean`, those at the local claims of one
fragment in `Model/Formula/Replacement.lean`. See `docs/two-foundations.md` §5, "Positions and
replacement". -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode

/-! ## Polarities and replacement -/

/-- A polarity for the claims `C`: the claims in a positive and in a negative position of a
predicate of the knowledge. A claim in a mixed position is in both. -/
structure Polarity (C : Type _) where
  /-- The claims in a positive position. -/
  pos : C → Prop
  /-- The claims in a negative position. -/
  neg : C → Prop

namespace Polarity

variable {C : Type _}

/-- The polarity on the left of a wand: positive and negative exchanged. -/
def flip (s : Polarity C) : Polarity C := ⟨s.neg, s.pos⟩

variable {PROP : Type _} [BI PROP]

/-- Replacement along `s` under the context `□ Q`: at a positive claim `G c` gives `G' c`, at a
negative one `G' c` gives `G c`. -/
structure Rel (s : Polarity C) (Q : PROP) (G G' : C → PROP) : Prop where
  /-- At a positive claim, `G c` gives `G' c`. -/
  pos : ∀ c, s.pos c → □ Q ∗ G c ⊢ G' c
  /-- At a negative claim, `G' c` gives `G c`. -/
  neg : ∀ c, s.neg c → □ Q ∗ G' c ⊢ G c

theorem Rel.flip {s : Polarity C} {Q : PROP} {G G' : C → PROP} (h : s.Rel Q G G') :
    s.flip.Rel Q G' G :=
  ⟨h.neg, h.pos⟩

end Polarity

/-- The predicate `P` moves along `s`: for every context `□ Q`, `P G` gives `P G'` under it for
every `G`, `G'` related along `s` under it. -/
def Moves {C : Type _} {PROP : Type _} [BI PROP] (s : Polarity C) (P : (C → PROP) → PROP) : Prop :=
  ∀ ⦃Q : PROP⦄ ⦃G G' : C → PROP⦄, s.Rel Q G G' → □ Q ∗ P G ⊢ P G'

namespace Moves

variable {C : Type _} {PROP : Type _} [BI PROP] {s : Polarity C} {P R : (C → PROP) → PROP}

/-! ## The rules, one per connective -/

theorem const (X : PROP) : Moves s (fun _ => X) :=
  fun _ _ _ _ => sep_elim_right

theorem pure (φ : Prop) : Moves s (fun _ => iprop(⌜φ⌝ : PROP)) :=
  const _

theorem claim {c : C} (hc : s.pos c) : Moves s (fun (G : C → PROP) => G c) :=
  fun _ _ _ h => h.pos c hc

theorem sep (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∗ R G)) :=
  fun _ _ _ h => (sep_mono_left intuitionistically_sep_idem.2).trans <|
    sep_sep_sep_comm.1.trans (sep_mono (hP h) (hR h))

theorem wand (hP : Moves s.flip P) (hR : Moves s R) : Moves s (fun G => iprop(P G -∗ R G)) := by
  intro Q G G' h
  iintro ⟨#HQ, HW⟩ HP
  iapply hR h
  isplitl []
  · iexact HQ
  iapply HW
  iapply hP h.flip
  isplitl []
  · iexact HQ
  · iexact HP

theorem or (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∨ R G)) :=
  fun _ _ _ h => sep_or_left.1.trans (or_mono (hP h) (hR h))

theorem and (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∧ R G)) :=
  fun _ _ _ h => and_intro ((sep_mono_right and_elim_l).trans (hP h))
    ((sep_mono_right and_elim_r).trans (hR h))

/-- An implication moves as a wand does: the context `□ Q` is `<pers> Q ∧ _`, which an implication
keeps. -/
theorem imp (hP : Moves s.flip P) (hR : Moves s R) : Moves s (fun G => iprop(P G → R G)) := by
  intro Q G G' h
  refine imp_intro ((and_mono_left persistently_and_intuitionistically_sep_left.2).trans ?_)
  have hl : iprop(<pers> Q ∧ P G') ⊢ P G :=
    persistently_and_intuitionistically_sep_left.1.trans (hP h.flip)
  refine (and_intro (and_elim_l.trans and_elim_l)
    (and_intro (and_elim_l.trans and_elim_r) ((and_mono_left and_elim_l).trans hl))).trans ?_
  exact (and_mono_right imp_elim_left).trans
    (persistently_and_intuitionistically_sep_left.1.trans (hR h))

theorem intuitionistically (hP : Moves s P) : Moves s (fun G => iprop(□ P G)) := by
  intro Q G G' h
  iintro ⟨#HQ, #HP⟩
  imodintro
  iapply hP h
  isplitl []
  · iexact HQ
  · iexact HP

theorem persistently (hP : Moves s P) : Moves s (fun G => iprop(<pers> P G)) := by
  intro Q G G' h
  iintro ⟨#HQ, #HP⟩
  imodintro
  iapply hP h
  isplitl []
  · iexact HQ
  · iexact HP

theorem bupd [BIUpdate PROP] (hP : Moves s P) : Moves s (fun G => iprop(|==> P G)) :=
  fun _ _ _ h => bupd_frame_left.trans (bupd_mono (hP h))

theorem «forall» {α : Sort _} {P : α → (C → PROP) → PROP} (hP : ∀ x, Moves s (P x)) :
    Moves s (fun G => iprop(∀ x, P x G)) :=
  fun _ _ _ h => forall_intro fun x => (sep_mono_right (forall_elim x)).trans (hP x h)

theorem «exists» {α : Sort _} {P : α → (C → PROP) → PROP} (hP : ∀ x, Moves s (P x)) :
    Moves s (fun G => iprop(∃ x, P x G)) :=
  fun _ _ _ h => sep_exists_left.1.trans (exists_mono fun x => hP x h)

theorem bigSepL {α : Type _} {P : α → (C → PROP) → PROP} {xs : List α}
    (hP : ∀ x ∈ xs, Moves s (P x)) : Moves s (fun G => iprop([∗list] x ∈ xs, P x G)) := by
  induction xs with
  | nil => exact const iprop(emp)
  | cons x xs ih =>
    exact sep (hP x List.mem_cons_self) (ih fun y hy => hP y (List.mem_cons_of_mem x hy))

/-! ## Weakening, composition and use -/

theorem weaken (hP : Moves s P) {s' : Polarity C} (hpos : ∀ c, s.pos c → s'.pos c)
    (hneg : ∀ c, s.neg c → s'.neg c) : Moves s' P :=
  fun _ _ _ h => hP ⟨fun c hc => h.pos c (hpos c hc), fun c hc => h.neg c (hneg c hc)⟩

/-- Composition: `P` along `t`, read at `fun c' => R c' G`, moves along `s` if each `R c'` moves
along `s` where `c'` is positive in `t` and along `s.flip` where it is negative. -/
theorem comp {C' : Type _} {t : Polarity C'} {P : (C' → PROP) → PROP}
    {R : C' → (C → PROP) → PROP} (hP : Moves t P) (hpos : ∀ c', t.pos c' → Moves s (R c'))
    (hneg : ∀ c', t.neg c' → Moves s.flip (R c')) :
    Moves s (fun G => P (fun c' => R c' G)) :=
  fun _ _ _ h => hP ⟨fun c' hc => hpos c' hc h, fun c' hc => hneg c' hc h.flip⟩

/-- A move with no context, which is `□ emp`. -/
theorem elim (hP : Moves s P) {G G' : C → PROP} (hpos : ∀ c, s.pos c → G c ⊢ G' c)
    (hneg : ∀ c, s.neg c → G' c ⊢ G c) : P G ⊢ P G' :=
  emp_sep.2.trans <| (sep_mono_left intuitionistically_emp.2).trans <|
    hP (Q := iprop(emp)) ⟨fun c hc => sep_elim_right.trans (hpos c hc),
      fun c hc => sep_elim_right.trans (hneg c hc)⟩

end Moves

end NoStepIndex

end

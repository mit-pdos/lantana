module

public import Iris.ProofMode

/-! # Polarities: replacing the knowledge inside a proposition

This file is the calculus by which a proof replaces the knowledge inside a proposition, such as
the meaning of a code; withdraw and deposit, which exchange what is known and the plain weakest
preconditions inside a proposition, are its uses (`ProgramLogic/Knowledge/Replacement.lean`,
`ProgramLogic/Formula/Replacement.lean`). A predicate of the knowledge `P : (C → PROP) → PROP`
moves along a polarity (`Moves s P`) when `P G` gives `P G'` wherever `G'` replaces `G` along it
(`Polarity.replaces`), and each connective has a rule.

A polarity gives the claims in a positive and in a negative position, and `s.replaces G G'` is
the proposition that `G c` gives `G' c` at a positive claim and `G' c` gives `G c` at a negative
one. A move takes it under `□`, as Iris-Lean's `BIMonoPred` takes its premise: the rules of `∗`
and `-∗` use it twice, those of `□` and `→` under a modality, and a replacement may rest on the
persistent hypotheses of a proof. See `docs/two-foundations.md` §5, "Positions and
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

/-- `G'` replaces `G` along `s`: at a positive claim `G c` gives `G' c`, at a negative one `G' c`
gives `G c`. Reducible, so that the proof mode takes it apart. -/
abbrev replaces (s : Polarity C) (G G' : C → PROP) : PROP :=
  iprop((∀ c, ⌜s.pos c⌝ → G c -∗ G' c) ∧ (∀ c, ⌜s.neg c⌝ → G' c -∗ G c))

theorem replaces_flip {s : Polarity C} {G G' : C → PROP} :
    s.flip.replaces G' G ⊣⊢ s.replaces G G' :=
  and_comm

end Polarity

/-- The predicate `P` moves along `s`: `P G` gives `P G'` where `G'` replaces `G` along `s`,
persistently. -/
def Moves {C : Type _} {PROP : Type _} [BI PROP] (s : Polarity C) (P : (C → PROP) → PROP) : Prop :=
  ∀ G G' : C → PROP, □ s.replaces G G' ∗ P G ⊢ P G'

namespace Moves

variable {C : Type _} {PROP : Type _} [BI PROP] {s : Polarity C} {P R : (C → PROP) → PROP}

/-! ## The rules, one per connective -/

theorem const (X : PROP) : Moves s (fun _ => X) :=
  fun _ _ => sep_elim_right

theorem pure (φ : Prop) : Moves s (fun _ => iprop(⌜φ⌝ : PROP)) :=
  const _

theorem claim {c : C} (hc : s.pos c) : Moves s (fun (G : C → PROP) => G c) := by
  intro G G'
  iintro ⟨#⟨Hpos, -⟩, HG⟩
  iapply Hpos $$ %c %hc HG

theorem sep (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∗ R G)) :=
  fun G G' => (sep_mono_left intuitionistically_sep_idem.2).trans <|
    sep_sep_sep_comm.1.trans (sep_mono (hP G G') (hR G G'))

theorem wand (hP : Moves s.flip P) (hR : Moves s R) : Moves s (fun G => iprop(P G -∗ R G)) := by
  intro G G'
  iintro ⟨#H, HW⟩ HP
  iapply hR G G'
  iframe H
  iapply HW
  iapply hP G' G
  iframe HP
  iapply intuitionistically_mono Polarity.replaces_flip.2 $$ H

theorem or (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∨ R G)) :=
  fun G G' => sep_or_left.1.trans (or_mono (hP G G') (hR G G'))

theorem and (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∧ R G)) :=
  fun G G' => and_intro ((sep_mono_right and_elim_l).trans (hP G G'))
    ((sep_mono_right and_elim_r).trans (hR G G'))

/-- An implication moves as a wand does: `□ X` is `<pers> X ∧ _`, which an implication keeps. -/
theorem imp (hP : Moves s.flip P) (hR : Moves s R) : Moves s (fun G => iprop(P G → R G)) := by
  intro G G'
  refine imp_intro ((and_mono_left persistently_and_intuitionistically_sep_left.2).trans ?_)
  have hl : iprop(<pers> s.replaces G G' ∧ P G') ⊢ P G :=
    persistently_and_intuitionistically_sep_left.1.trans <|
      (sep_mono_left (intuitionistically_mono Polarity.replaces_flip.2)).trans (hP G' G)
  refine (and_intro (and_elim_l.trans and_elim_l)
    (and_intro (and_elim_l.trans and_elim_r) ((and_mono_left and_elim_l).trans hl))).trans ?_
  exact (and_mono_right imp_elim_left).trans
    (persistently_and_intuitionistically_sep_left.1.trans (hR G G'))

theorem intuitionistically (hP : Moves s P) : Moves s (fun G => iprop(□ P G)) := by
  intro G G'
  iintro ⟨#H, #HP⟩
  imodintro
  iapply hP G G'
  iframe H HP

theorem persistently (hP : Moves s P) : Moves s (fun G => iprop(<pers> P G)) := by
  intro G G'
  iintro ⟨#H, #HP⟩
  imodintro
  iapply hP G G'
  iframe H HP

theorem bupd [BIUpdate PROP] (hP : Moves s P) : Moves s (fun G => iprop(|==> P G)) :=
  fun G G' => bupd_frame_left.trans (bupd_mono (hP G G'))

theorem «forall» {α : Sort _} {P : α → (C → PROP) → PROP} (hP : ∀ x, Moves s (P x)) :
    Moves s (fun G => iprop(∀ x, P x G)) :=
  fun G G' => forall_intro fun x => (sep_mono_right (forall_elim x)).trans (hP x G G')

theorem «exists» {α : Sort _} {P : α → (C → PROP) → PROP} (hP : ∀ x, Moves s (P x)) :
    Moves s (fun G => iprop(∃ x, P x G)) :=
  fun G G' => sep_exists_left.1.trans (exists_mono fun x => hP x G G')

theorem bigSepL {α : Type _} {P : α → (C → PROP) → PROP} {xs : List α}
    (hP : ∀ x ∈ xs, Moves s (P x)) : Moves s (fun G => iprop([∗list] x ∈ xs, P x G)) := by
  induction xs with
  | nil => exact const iprop(emp)
  | cons x xs ih =>
    exact sep (hP x List.mem_cons_self) (ih fun y hy => hP y (List.mem_cons_of_mem x hy))

/-! ## Weakening, composition and use -/

theorem weaken (hP : Moves s P) {s' : Polarity C} (hpos : ∀ c, s.pos c → s'.pos c)
    (hneg : ∀ c, s.neg c → s'.neg c) : Moves s' P := by
  intro G G'
  iintro ⟨#⟨Hpos, Hneg⟩, HP⟩
  iapply hP G G'
  iframe HP
  imodintro
  isplit
  · iintro %c %hc HG
    iapply Hpos $$ %c %(hpos c hc) HG
  · iintro %c %hc HG
    iapply Hneg $$ %c %(hneg c hc) HG

/-- Composition: `P` along `t`, read at `fun c' => R c' G`, moves along `s` if each `R c'` moves
along `s` where `c'` is positive in `t` and along `s.flip` where it is negative. -/
theorem comp {C' : Type _} {t : Polarity C'} {P : (C' → PROP) → PROP}
    {R : C' → (C → PROP) → PROP} (hP : Moves t P) (hpos : ∀ c', t.pos c' → Moves s (R c'))
    (hneg : ∀ c', t.neg c' → Moves s.flip (R c')) :
    Moves s (fun G => P (fun c' => R c' G)) := by
  intro G G'
  iintro ⟨#H, HP⟩
  iapply hP (fun c' => R c' G) (fun c' => R c' G')
  iframe HP
  imodintro
  isplit
  · iintro %c' %hc HR
    iapply hpos c' hc G G'
    iframe H HR
  · iintro %c' %hc HR
    iapply hneg c' hc G' G
    iframe HR
    iapply intuitionistically_mono Polarity.replaces_flip.2 $$ H

/-- A move with no hypothesis: the replacement is given by entailments. -/
theorem elim (hP : Moves s P) {G G' : C → PROP} (hpos : ∀ c, s.pos c → G c ⊢ G' c)
    (hneg : ∀ c, s.neg c → G' c ⊢ G c) : P G ⊢ P G' := by
  refine emp_sep.2.trans <| (sep_mono_left ?_).trans (hP G G')
  iintro -
  imodintro
  isplit
  · iintro %c %hc HG
    iapply hpos c hc $$ HG
  · iintro %c %hc HG
    iapply hneg c hc $$ HG

end Moves

end NoStepIndex

end

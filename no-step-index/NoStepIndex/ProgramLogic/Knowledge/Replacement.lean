module

public import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # Replacement: a predicate of the knowledge, moved along a polarity

The rules of one claim by its position (`ProgramLogic/Knowledge/Positions.lean`), generalised to a
predicate of the knowledge `P : (C → PROP) → PROP`, a proposition that mentions claims at the
knowledge `G`; it needs no syntax, no rank and no program. A polarity (`Polarity`) gives the claims
in a positive and in a negative position, and `P` moves along it (`Moves`) when it goes from `G` to
every `G'` related along it, with one rule per connective. The context of a move is `□ Q`,
persistent and affine in every BI, so the rules need no affinity of the BI. At a family of claims a
predicate that moves is withdrawn from what is known to the plain weakest preconditions at what is
known, or deposited back, given a bridge at the claims of one sign. A move does not prove `P`, and
it replaces a claim as a whole. See `docs/two-foundations.md` §5, "Positions and replacement". -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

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

/-! ## At a family of claims -/

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} {A : Claims PROP Nm K Expr Val C} {S : NSet Nm}
  {J : CallSpec PROP Nm Expr Val} {G : C → PROP} {s : Polarity C} {P : (C → PROP) → PROP}

/-- What is known and the plain weakest preconditions at what is known are related along `s` under
`□ Q`, given a bridge at every negative claim. So `hP (Claims.rel_withdraw h)` is `□ Q ∗ P K ⊢ P W`.
-/
theorem rel_withdraw {Q : PROP}
    (h : ∀ c, s.neg c → □ Q ∗ A.plain S J (A.known S J) c ⊢ A.known S J c) :
    s.Rel Q (A.known S J) (A.plain S J (A.known S J)) :=
  ⟨fun _ _ => sep_elim_right.trans known_pwp, h⟩

/-- The plain weakest preconditions at what is known and what is known are related along `s` under
`□ Q`, given a bridge at every positive claim. -/
theorem rel_deposit {Q : PROP}
    (h : ∀ c, s.pos c → □ Q ∗ A.plain S J (A.known S J) c ⊢ A.known S J c) :
    s.Rel Q (A.plain S J (A.known S J)) (A.known S J) :=
  ⟨h, fun _ _ => sep_elim_right.trans known_pwp⟩

/-- Withdraw: a predicate that moves, at what is known, gives itself at the plain weakest
preconditions at what is known, given a bridge at every negative claim (`h`). -/
theorem withdraw (hP : Moves s P)
    (h : ∀ c, s.neg c → A.plain S J (A.known S J) c ⊢ A.known S J c) :
    P (A.known S J) ⊢ P (A.plain S J (A.known S J)) :=
  hP.elim (fun _ _ => known_pwp) h

/-- Deposit: a predicate that moves, at the plain weakest preconditions at what is known, gives
itself at what is known, given a bridge at every positive claim (`h`). -/
theorem deposit (hP : Moves s P)
    (h : ∀ c, s.pos c → A.plain S J (A.known S J) c ⊢ A.known S J c) :
    P (A.plain S J (A.known S J)) ⊢ P (A.known S J) :=
  hP.elim h fun _ _ => known_pwp

theorem positive (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (A.known S J) ⊢ P (A.plain S J (A.known S J)) :=
  withdraw hP fun c hc => (h c hc).elim

theorem negative (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P (A.plain S J (A.known S J)) ⊢ P (A.known S J) :=
  deposit hP fun c hc => (h c hc).elim

/-- A predicate that moves along a polarity with no negative claim goes from what is known to every
global knowledge. -/
theorem Global.positive (hG : A.Global S J G) (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (A.known S J) ⊢ P G :=
  hP.elim (fun c _ => hG.known_le c) fun c hc => (h c hc).elim

theorem Global.negative (hG : A.Global S J G) (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P G ⊢ P (A.known S J) :=
  hP.elim (fun c hc => (h c hc).elim) fun c _ => hG.known_le c

end Claims

end NoStepIndex

end

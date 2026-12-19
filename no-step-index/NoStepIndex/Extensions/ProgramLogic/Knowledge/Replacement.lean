module

public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.Extensions.Model.Knowledge.Polarity

/-! # Replacement at a family of claims

A predicate of the knowledge that moves along a polarity goes from what is known to the plain
weakest preconditions at what is known (`Claims.withdraw`), and back (`Claims.deposit`). A known
claim gives its plain weakest precondition, so withdraw is free at the positive claims and deposit
at the negative ones; at the others each asks a bridge back to the known claim, which may be a
persistent proposition (`Claims.withdraw_persistent`). See `docs/two-foundations.md` §5,
"Positions and replacement". -/

@[expose] public section

namespace NoStepIndex
open Iris BI
open Iris.ProgramLogic
open Ordinals (Ordinal)

namespace Claims

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {C : Type _} {A : Claims B GF U Expr Val C} {β : Bound Ordinal.{0}}
  {J : CallSpec B GF Expr Val} {G : C → iProp B GF} {s : Polarity C}
  {P : (C → iProp B GF) → iProp B GF}

theorem replaces_known_plain :
    s.replaces (A.known β J) (A.plain β J (A.known β J)) ⊣⊢
      iprop(∀ c, ⌜s.neg c⌝ → A.plain β J (A.known β J) c -∗ A.known β J c) :=
  ⟨and_elim_r, and_intro
    (forall_intro fun _ => imp_intro (wand_intro (sep_elim_right.trans known_plain))) .rfl⟩

theorem replaces_plain_known :
    s.replaces (A.plain β J (A.known β J)) (A.known β J) ⊣⊢
      iprop(∀ c, ⌜s.pos c⌝ → A.plain β J (A.known β J) c -∗ A.known β J c) :=
  Polarity.replaces_flip.symm.trans (replaces_known_plain (s := s.flip))

theorem withdraw_persistent (hP : Moves s P) :
    □ (∀ c, ⌜s.neg c⌝ → A.plain β J (A.known β J) c -∗ A.known β J c) ∗ P (A.known β J) ⊢
      P (A.plain β J (A.known β J)) :=
  (sep_mono_left (intuitionistically_mono replaces_known_plain.2)).trans (hP _ _)

theorem deposit_persistent (hP : Moves s P) :
    □ (∀ c, ⌜s.pos c⌝ → A.plain β J (A.known β J) c -∗ A.known β J c) ∗
        P (A.plain β J (A.known β J)) ⊢
      P (A.known β J) :=
  (sep_mono_left (intuitionistically_mono replaces_plain_known.2)).trans (hP _ _)

theorem withdraw (hP : Moves s P)
    (h : ∀ c, s.neg c → A.plain β J (A.known β J) c ⊢ A.known β J c) :
    P (A.known β J) ⊢ P (A.plain β J (A.known β J)) :=
  hP.elim (fun _ _ => known_plain) h

theorem deposit (hP : Moves s P)
    (h : ∀ c, s.pos c → A.plain β J (A.known β J) c ⊢ A.known β J c) :
    P (A.plain β J (A.known β J)) ⊢ P (A.known β J) :=
  hP.elim h fun _ _ => known_plain

theorem positive (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (A.known β J) ⊢ P (A.plain β J (A.known β J)) :=
  withdraw hP fun c hc => (h c hc).elim

theorem negative (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P (A.plain β J (A.known β J)) ⊢ P (A.known β J) :=
  deposit hP fun c hc => (h c hc).elim

theorem Generated.positive (hG : A.Generated β J G) (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (A.known β J) ⊢ P G :=
  hP.elim (fun c _ => hG.known_le c) fun c hc => (h c hc).elim

theorem Generated.negative (hG : A.Generated β J G) (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P G ⊢ P (A.known β J) :=
  hP.elim (fun c hc => (h c hc).elim) fun c _ => hG.known_le c

end Claims

end NoStepIndex

end

import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # Replacement: a predicate of the knowledge, moved along a polarity

The rules of one claim by its position (`NoStepIndex/ProgramLogic/Knowledge/Positions.lean`),
generalised to a whole predicate of the knowledge. A *predicate of the knowledge* is any
`P : (C → PROP) → PROP` over a BI `PROP` and a type `C` of claims: a proposition that mentions the
claims at the knowledge `G`, such as the reading of a formula or a contract `G a -∗ G b`. Which
knowledge may replace `G` in it depends on the positions of the claims, and that is a judgment
about `P` alone: it needs no syntax of propositions, no rank and no program.

* **A polarity** (`Polarity`) gives the claims in a positive position (`pos`) and the claims in a
  negative position (`neg`) of a predicate. They may overlap: a claim in a mixed position is in
  both. On the left of a wand the two are exchanged (`Polarity.flip`).
* **Replacement along a polarity** (`Polarity.Rel s Q G G'`): at every positive claim `G c` gives
  `G' c`, and at every negative claim `G' c` gives `G c`, under the context `□ Q`.
* **A predicate moves along a polarity** (`Moves s P`) when, for every context `□ Q` and every two
  knowledges `G`, `G'` related along `s` under it, `P G` gives `P G'` under it. The context is
  `□ Q` for any `Q`, so it is persistent and affine in every BI: it is dropped where a part of the
  predicate does not depend on the knowledge, and duplicated at a wand. So the rules below need
  no affinity of the BI. A move with no context is `Moves.elim`.

| Rule | A predicate that moves along `s` |
|---|---|
| `Moves.const`, `Moves.pure` | one that does not depend on the knowledge (along every polarity) |
| `Moves.claim` | `fun G => G c`, if `c` is positive in `s` |
| `Moves.sep`, `Moves.and`, `Moves.or` | `P G ∗ R G`, `P G ∧ R G`, `P G ∨ R G`, if `P` and `R` do |
| `Moves.wand`, `Moves.imp` | `P G -∗ R G`, `P G → R G`, if `R` does and `P` along `s.flip` |
| `Moves.intuitionistically` | `□ P G`, if `P` does |
| `Moves.persistently`, `Moves.bupd` | `<pers> P G` and the basic update of `P G`, if `P` does |
| `Moves.forall`, `Moves.exists` | `∀ x, P x G`, `∃ x, P x G`, if every `P x` does |
| `Moves.comp` | `P (fun c' => R c' G)`, if `P` does along `t`, and `R c'` by the sign of `c'` |
| `Moves.weaken` | `P` along `s'`, if `P` does and `s'` has more positive and negative claims |
| `Moves.elim` | (use) `P G ⊢ P G'`, for `G` and `G'` related along `s` with no context |

In `Moves.comp`, `R c'` moves along `s` if `c'` is positive in `t`, and along `s.flip` if it is
negative there.

**At a family of claims.** For a family of claims `A` over a domain `S` (`Claims`), write
`K := A.known S ∅` for what is known and `W c := A.plain S K c` for the plain weakest
precondition of `c` at what is known, as `Positions.lean` does. A known claim gives its plain
weakest precondition (`Claims.known_pwp`): it runs. The converse, `W c ⊢ K c`, is *a bridge*: it
holds when the world and the postcondition of `c` are stable (`Claims.stable_call`) and fails in
general (`NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnown.lean`). So every positive claim
may be withdrawn from what is known for free and every negative one deposited for free; the other
direction needs a bridge. For any predicate `P` that moves along `s` (under a persistent context
that gives the bridges, `P` is applied to the relation: `hP (Claims.rel_withdraw h)` is
`□ Q ∗ P K ⊢ P W`):

| Rule | Statement |
|---|---|
| `Claims.withdraw` | `P K ⊢ P W`, given a bridge at every negative claim |
| `Claims.deposit` | `P W ⊢ P K`, given a bridge at every positive claim |
| `Claims.rel_withdraw` | `s.Rel Q K W`, given a bridge under `□ Q` at every negative claim |
| `Claims.rel_deposit` | `s.Rel Q W K`, given a bridge under `□ Q` at every positive claim |
| `Claims.positive` | `P K ⊢ P W`, with no negative claim |
| `Claims.negative` | `P W ⊢ P K`, with no positive claim |
| `Claims.Global.positive` | `P (A.known S J) ⊢ P G` at a global knowledge `G`, no negative claim |
| `Claims.Global.negative` | `P G ⊢ P (A.known S J)` at a global knowledge `G`, no positive claim |

The rules of `Positions.lean` are the cases of one claim and of a wand between two (the examples
at the end of this file): `Claims.known_pwp` is `Claims.positive` at `fun G => G c`;
`Claims.negative_intro` is `Claims.negative` at `fun G => G c -∗ X`; `Claims.negative_elim` is
`Moves.elim` from what is known to the constant knowledge `fun _ => D`;
`Claims.mixed_intro_plain` is `Claims.deposit` at `fun G => G a -∗ G b`;
and `Claims.mixed_elim` is `Claims.positive` at its output, then `Claims.negative_elim` at its
input (two moves, since `a` and `b` may be one claim, in both positions).

**Separate judgments.** Interpretation, replacement and the right to establish a claim are
separate. `Moves s P` says how `P` changes with the knowledge: moving a predicate does not prove
it, and it needs `P` at the knowledge it moves from. The bridges are hypotheses, never given by a
move. A known claim is still introduced by its own rule (`Claims.known_intro`,
`Claims.known_of_plain`, `Claims.mixed_intro`, which proves the validity of its output instead of
replacing it). And replacement does not look inside a claim: `G c` is replaced as a whole, the
postcondition of `c` is read at the knowledge where the claim runs, and a claim nested in a
postcondition is replaced by a second move, after the run. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

/-! ## Polarities and replacement -/

/-- **A polarity** for the claims `C`: the claims in a positive position (`pos`) and the claims in
a negative position (`neg`) of a predicate of the knowledge. They may overlap: a claim in a mixed
position is in both. -/
structure Polarity (C : Type _) where
  /-- The claims in a positive position. -/
  pos : C → Prop
  /-- The claims in a negative position. -/
  neg : C → Prop

namespace Polarity

variable {C : Type _}

/-- The polarity on the left of a wand: the positive claims of `s` are negative there, and the
negative ones positive. -/
def flip (s : Polarity C) : Polarity C := ⟨s.neg, s.pos⟩

/-- Flipping twice is the identity. -/
@[simp] theorem flip_flip (s : Polarity C) : s.flip.flip = s := rfl

variable {PROP : Type _} [BI PROP]

/-- **Replacement along a polarity**, under the context `□ Q`: at every positive claim of `s`,
`G c` gives `G' c`; at every negative one, `G' c` gives `G c`. -/
structure Rel (s : Polarity C) (Q : PROP) (G G' : C → PROP) : Prop where
  /-- At a positive claim, `G c` gives `G' c`. -/
  pos : ∀ c, s.pos c → □ Q ∗ G c ⊢ G' c
  /-- At a negative claim, `G' c` gives `G c`. -/
  neg : ∀ c, s.neg c → □ Q ∗ G' c ⊢ G c

/-- A replacement along `s` is one in the other direction along the flipped polarity. -/
theorem Rel.flip {s : Polarity C} {Q : PROP} {G G' : C → PROP} (h : s.Rel Q G G') :
    s.flip.Rel Q G' G :=
  ⟨h.neg, h.pos⟩

end Polarity

/-- **A predicate of the knowledge moves along a polarity** `s`: for every context `□ Q` and every
two knowledges `G` and `G'` related along `s` under it (`Polarity.Rel`), `P G` gives `P G'` under
it. -/
def Moves {C : Type _} {PROP : Type _} [BI PROP] (s : Polarity C) (P : (C → PROP) → PROP) : Prop :=
  ∀ ⦃Q : PROP⦄ ⦃G G' : C → PROP⦄, s.Rel Q G G' → □ Q ∗ P G ⊢ P G'

namespace Moves

variable {C : Type _} {PROP : Type _} [BI PROP] {s : Polarity C} {P R : (C → PROP) → PROP}

/-! ## The rules, one per connective -/

/-- **A predicate that does not depend on the knowledge** moves along every polarity: the context
is dropped. -/
theorem const (X : PROP) : Moves s (fun _ => X) :=
  fun _ _ _ _ => sep_elim_right

/-- **A pure fact** moves along every polarity (`Moves.const`). -/
theorem pure (φ : Prop) : Moves s (fun _ => iprop(⌜φ⌝ : PROP)) :=
  const _

/-- **A claim in a positive position** moves along a polarity where it is positive. -/
theorem claim {c : C} (hc : s.pos c) : Moves s (fun (G : C → PROP) => G c) :=
  fun _ _ _ h => h.pos c hc

/-- **A separating conjunction** moves where both sides move: the context is duplicated. -/
theorem sep (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∗ R G)) :=
  fun _ _ _ h => (sep_mono_left intuitionistically_sep_idem.2).trans <|
    sep_sep_sep_comm.1.trans (sep_mono (hP h) (hR h))

/-- **A wand** moves where its right side moves and its left side moves along the flipped polarity:
the argument is moved back, under a copy of the context. -/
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

/-- **A disjunction** moves where both sides move. -/
theorem or (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∨ R G)) :=
  fun _ _ _ h => sep_or_left.1.trans (or_mono (hP h) (hR h))

/-- **A conjunction** moves where both sides move. -/
theorem and (hP : Moves s P) (hR : Moves s R) : Moves s (fun G => iprop(P G ∧ R G)) :=
  fun _ _ _ h => and_intro ((sep_mono_right and_elim_l).trans (hP h))
    ((sep_mono_right and_elim_r).trans (hR h))

/-- **An implication** moves where its right side moves and its left side moves along the flipped
polarity, as a wand: the context `□ Q` is the conjunction `<pers> Q ∧ _`, which an implication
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

/-- **An intuitionistic modality** moves where its body moves: the context is intuitionistic. -/
theorem intuitionistically (hP : Moves s P) : Moves s (fun G => iprop(□ P G)) := by
  intro Q G G' h
  iintro ⟨#HQ, #HP⟩
  imodintro
  iapply hP h
  isplitl []
  · iexact HQ
  · iexact HP

/-- **A persistence modality** moves where its body moves. -/
theorem persistently (hP : Moves s P) : Moves s (fun G => iprop(<pers> P G)) := by
  intro Q G G' h
  iintro ⟨#HQ, #HP⟩
  imodintro
  iapply hP h
  isplitl []
  · iexact HQ
  · iexact HP

/-- **A basic update** moves where its body moves: the context is framed into it. -/
theorem bupd [BIUpdate PROP] (hP : Moves s P) : Moves s (fun G => iprop(|==> P G)) :=
  fun _ _ _ h => bupd_frame_left.trans (bupd_mono (hP h))

/-- **A universal quantifier** moves where its body moves at every value. -/
theorem «forall» {α : Sort _} {P : α → (C → PROP) → PROP} (hP : ∀ x, Moves s (P x)) :
    Moves s (fun G => iprop(∀ x, P x G)) :=
  fun _ _ _ h => forall_intro fun x => (sep_mono_right (forall_elim x)).trans (hP x h)

/-- **An existential quantifier** moves where its body moves at every value. -/
theorem «exists» {α : Sort _} {P : α → (C → PROP) → PROP} (hP : ∀ x, Moves s (P x)) :
    Moves s (fun G => iprop(∃ x, P x G)) :=
  fun _ _ _ h => sep_exists_left.1.trans (exists_mono fun x => hP x h)

/-! ## Weakening, composition and use -/

/-- **Weakening of the polarity.** A predicate that moves along `s` moves along every polarity with
more positive and more negative claims: the replacement along it is one along `s`. -/
theorem weaken (hP : Moves s P) {s' : Polarity C} (hpos : ∀ c, s.pos c → s'.pos c)
    (hneg : ∀ c, s.neg c → s'.neg c) : Moves s' P :=
  fun _ _ _ h => hP ⟨fun c hc => h.pos c (hpos c hc), fun c hc => h.neg c (hneg c hc)⟩

/-- **Composition.** A predicate `P` of a knowledge of the claims `C'` that moves along `t`, read
at the knowledge `fun c' => R c' G` given by predicates `R c'` of a knowledge of the claims `C`,
moves along `s` if each `R c'` moves along `s` where `c'` is positive in `t`, and along `s.flip`
where it is negative. -/
theorem comp {C' : Type _} {t : Polarity C'} {P : (C' → PROP) → PROP}
    {R : C' → (C → PROP) → PROP} (hP : Moves t P) (hpos : ∀ c', t.pos c' → Moves s (R c'))
    (hneg : ∀ c', t.neg c' → Moves s.flip (R c')) :
    Moves s (fun G => P (fun c' => R c' G)) :=
  fun _ _ _ h => hP ⟨fun c' hc => hpos c' hc h, fun c' hc => hneg c' hc h.flip⟩

/-- **A move with no context.** A predicate that moves along `s` gives `P G'` from `P G` when, at
every positive claim, `G c` gives `G' c`, and at every negative one, `G' c` gives `G c`: the
context is `□ emp`, which is `emp`. -/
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
  {J : Iface PROP Nm Expr Val} {G : C → PROP} {s : Polarity C} {P : (C → PROP) → PROP}

/-- **The relation of a withdrawal.** What is known and the plain weakest preconditions at what
is known are related along `s`, under a context `□ Q` that gives a bridge at every negative
claim. The positive claims need none: a known claim runs (`known_pwp`). A predicate `P` that
moves along `s`, applied to it, gives `□ Q ∗ P K ⊢ P W`. -/
theorem rel_withdraw {Q : PROP}
    (h : ∀ c, s.neg c → □ Q ∗ A.plain S (A.known S ∅) c ⊢ A.known S ∅ c) :
    s.Rel Q (A.known S ∅) (A.plain S (A.known S ∅)) :=
  ⟨fun _ _ => sep_elim_right.trans known_pwp, h⟩

/-- **The relation of a deposit.** The plain weakest preconditions at what is known and what is
known are related along `s`, under a context `□ Q` that gives a bridge at every positive claim.
The negative claims need none: a known claim runs (`known_pwp`). A predicate `P` that moves
along `s`, applied to it, gives `□ Q ∗ P W ⊢ P K`. -/
theorem rel_deposit {Q : PROP}
    (h : ∀ c, s.pos c → □ Q ∗ A.plain S (A.known S ∅) c ⊢ A.known S ∅ c) :
    s.Rel Q (A.plain S (A.known S ∅)) (A.known S ∅) :=
  ⟨h, fun _ _ => sep_elim_right.trans known_pwp⟩

/-- **Withdraw.** A predicate that moves along `s`, at what is known, gives itself at the plain
weakest preconditions at what is known, given a bridge at every negative claim. The positive
claims need none: a known claim runs (`known_pwp`). -/
theorem withdraw (hP : Moves s P)
    (h : ∀ c, s.neg c → A.plain S (A.known S ∅) c ⊢ A.known S ∅ c) :
    P (A.known S ∅) ⊢ P (A.plain S (A.known S ∅)) :=
  hP.elim (fun _ _ => known_pwp) h

/-- **Deposit.** A predicate that moves along `s`, at the plain weakest preconditions at what is
known, gives itself at what is known, given a bridge at every positive claim. The negative
claims need none: a known claim runs (`known_pwp`). -/
theorem deposit (hP : Moves s P)
    (h : ∀ c, s.pos c → A.plain S (A.known S ∅) c ⊢ A.known S ∅ c) :
    P (A.plain S (A.known S ∅)) ⊢ P (A.known S ∅) :=
  hP.elim h fun _ _ => known_pwp

/-- **A positive predicate needs no bridge**: a predicate that moves along a polarity with no
negative claim, at what is known, gives itself at the plain weakest preconditions at what is
known (`withdraw` with no bridge to give). -/
theorem positive (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (A.known S ∅) ⊢ P (A.plain S (A.known S ∅)) :=
  withdraw hP fun c hc => (h c hc).elim

/-- **A negative predicate needs no bridge**: a predicate that moves along a polarity with no
positive claim, at the plain weakest preconditions at what is known, gives itself at what is
known (`deposit` with no bridge to give). -/
theorem negative (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P (A.plain S (A.known S ∅)) ⊢ P (A.known S ∅) :=
  deposit hP fun c hc => (h c hc).elim

/-- **A positive predicate is monotone from what is known to every global knowledge**: a
predicate that moves along a polarity with no negative claim, at what is known, gives itself at
every global knowledge, which contains what is known (`Global.le`). -/
theorem Global.positive (hG : A.Global S J G) (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (A.known S J) ⊢ P G :=
  hP.elim (fun c _ => hG.le c) fun c hc => (h c hc).elim

/-- **A negative predicate is antitone from what is known to every global knowledge**: a
predicate that moves along a polarity with no positive claim, at a global knowledge, gives itself
at what is known. -/
theorem Global.negative (hG : A.Global S J G) (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P G ⊢ P (A.known S J) :=
  hP.elim (fun c hc => (h c hc).elim) fun c _ => hG.le c

/-! ## The rules of one claim, as cases -/

/-- `Claims.negative_intro` is `Claims.negative` at one claim in a negative position. -/
example {c : C} (X : PROP) :
    (A.plain S (A.known S ∅) c -∗ X) ⊢ (A.known S ∅ c -∗ X) :=
  negative (s := ⟨fun _ => False, (· = c)⟩) (P := fun G => iprop(G c -∗ X))
    (Moves.wand (Moves.claim rfl) (Moves.const X)) fun _ h => h

/-- `Claims.mixed_intro_plain` is `Claims.deposit` at a wand between two claims: its input `a`
is negative and needs no bridge, its output `b` is positive and needs one. -/
example {a b : C} (h : A.plain S (A.known S ∅) b ⊢ A.known S ∅ b) :
    (A.plain S (A.known S ∅) a -∗ A.plain S (A.known S ∅) b) ⊢
      (A.known S ∅ a -∗ A.known S ∅ b) :=
  deposit (s := ⟨(· = b), (· = a)⟩) (P := fun G => iprop(G a -∗ G b))
    (Moves.wand (Moves.claim rfl) (Moves.claim rfl)) fun _ hc => hc ▸ h

/-- `Claims.mixed_elim` is two moves: its output `b` is withdrawn with its input fixed
(`Claims.positive`, no bridge), then its input `a` is replaced by anything that gives the known
claim (`Claims.negative_elim`, as `Moves.elim` from what is known to the constant knowledge
`fun _ => D`). Two moves, since `a` and `b` may be one claim, in both positions. -/
example {a b : C} {D : PROP} (h : D ⊢ A.known S ∅ a) :
    (A.known S ∅ a -∗ A.known S ∅ b) ⊢ (D -∗ A.plain S (A.known S ∅) b) :=
  (positive (s := ⟨(· = b), fun _ => False⟩) (P := fun G => iprop(A.known S ∅ a -∗ G b))
      (Moves.wand (Moves.const _) (Moves.claim rfl)) fun _ h => h).trans <|
    Moves.elim (s := ⟨fun _ => False, (· = a)⟩) (G' := fun _ => D)
      (P := fun G => iprop(G a -∗ A.plain S (A.known S ∅) b))
      (Moves.wand (Moves.claim rfl) (Moves.const _)) (fun _ h => h.elim) fun _ hc => hc ▸ h

end Claims

end NoStepIndex

import NoStepIndex.ProgramLogic.Formula.Formula

/-! # Variance: the views of a formula, by direction

A formula of the rank `r` is read at a knowledge (`Level.eval`,
`NoStepIndex/ProgramLogic/Formula/Formula.lean`), and at what is known its call leaves are known
claims. A user often wants to see a call leaf as something else: as the weakest precondition at
what is known of its expression (`Level.wp`), which runs, or as a requirement that a provider can
give. Which replacement is sound depends on where the leaf is. Where the formula is used, the
replacement must follow from the claim; where the formula is established, it must give the
claim; and the left of a wand turns one into the other. This file walks a whole formula and
replaces every call leaf in the direction of its position.

**Directions.** A formula is read in a direction (`Direction`). *Outward* is what is obtained
from its reading, for instance after the formula is taken out of an invariant; *inward* is what
suffices to give its reading, for instance to put it into one. The left of a wand has the
opposite direction (`Direction.flip`). The entailment in a direction (`Direction.Entails`) is
`P ⊢ Q` outward and `Q ⊢ P` inward, where `P` is the reading and `Q` the view.

**Strategies and views.** A strategy at a knowledge `G` (`Strategy`) reads a call leaf in each
direction from the view of its postcondition (`Strategy.read`), says what condition that reading
needs (`Strategy.need`), and is sound at the leaf: when the view of the postcondition is sound in
a direction and the condition holds, the reading of the claim at `G` is sound in that direction
(`Strategy.sound_call`). The view of a formula under a strategy in a direction (`Strategy.view`)
reads every call leaf by the strategy in the direction of its position, a native leaf as its
lifting and the connectives as themselves. A ghost leaf is the name of its formula and is never
rewritten: it reads as at the level, whatever the strategy. The obligations of a view
(`Strategy.Obligations`) are the conditions at every call leaf, those of the postconditions
included.

**Soundness** (`Strategy.sound`). At a global knowledge, when its obligations hold, the reading
of a formula entails its outward view and is entailed by its inward view. At a global knowledge a
call leaf reads as its claim (`Level.read_call`), so the strategy applies at the leaf; no
invariant is moved through an entailment, since a ghost leaf is left as it is.

**Positions.** The rules of a claim in a position
(`NoStepIndex/ProgramLogic/Knowledge/Positions.lean`) are the cases of one call leaf and of a
wand between two; there the plain weakest precondition of a claim at what is known is the
weakest precondition at what is known of its expression (`Level.plain_eq_wp`). Outward, a known
claim in a positive position gives its weakest precondition at what is known
(`Claims.known_pwp`), and in a negative position anything that gives the known claim may replace
it (`Claims.negative_elim`). Inward, a negative position is introduced from the weakest
precondition at what is known for free (`Claims.negative_intro`), and a positive one needs a
bridge (as `Claims.stable_call` gives one). A wand between two claims takes one rule on each side
(`Claims.mixed_elim`, `Claims.mixed_intro_plain`). The traversal is their induction over the
syntax: it applies them at every call leaf of a whole formula, through every connective, and on
into the postconditions, where call leaves may be nested
(`NoStepIndex/Examples/ProgramLogic/Formula/Nested.lean`). This is what a syntax of contracts
buys: a contract given as a proposition has no leaves to walk.

**The instances.**

* *A sufficient requirement* (`Strategy.adapt D`). Outward a call reads as the weakest
  precondition at what is known of its expression (a known claim runs, `Level.run`); inward it
  reads as `D c`, any requirement that gives the known claim. No condition is needed
  (`Level.bounds`). With `D` what is known itself, the inputs of a contract stay known claims
  while its outputs run.
* *The weakest precondition at what is known* (`Strategy.wp`). Every call reads as the weakest
  precondition at what is known of its expression, in both directions and in the
  postconditions too; the view is the same in both directions (`Level.direction_independent`),
  and is written `Level.wpView`. Inward a call needs a *bridge* (`Level.Bridge`): its weakest
  precondition at what is known, at its own postcondition, which is its plain weakest
  precondition at what is known (`Level.plain_eq_wp`), gives the known claim. So the reading
  gives the view when every negative call has a bridge (`Level.withdraw`), and the view gives the
  reading when every positive call has one (`Level.deposit`).
* *Formulas of one sign* (`Form.OneSign`). Outward, every call leaf is in a positive position;
  inward, every one is in a negative position; postconditions included. Then no bridge is
  needed: the reading of a positive formula gives its view (`Level.positive`), and that of a
  negative one is given by it (`Level.negative`).
* *Another knowledge* (`Strategy.changeKnowledge G H`). Every call reads as the claim at `H`,
  when `G c` and `H c` compare in the direction; at a global `H` the view is the reading at `H`
  (`Strategy.view_changeKnowledge`). So between two global knowledges, one below the other at
  every claim, the reading of a formula of one sign is monotone in the knowledge
  (`Level.eval_mono`): outward if its calls are positive, inward if they are negative.

| Statement | Here |
|---|---|
| the directions, and the one on the left of a wand | `Direction`, `Direction.flip` |
| the entailment in a direction | `Direction.Entails` |
| a strategy at a knowledge: reading, need, soundness at a call leaf | `Strategy` |
| the view of a formula, and its obligations | `Strategy.view`, `Strategy.Obligations` |
| **the views are sound** at a global knowledge | `Strategy.sound` |
| the obligations from the needs | `Strategy.obligations_of_need` |
| the obligations of a formula of one sign | `Strategy.obligations_of_oneSign` |
| a sufficient requirement, with no condition | `Strategy.adapt`, `Level.bounds` |
| every call as its weakest precondition at what is known | `Strategy.wp`, `Level.wpView` |
| that view is the same in both directions | `Level.direction_independent` |
| the bridge of a claim | `Level.Bridge` |
| withdraw and deposit the weakest preconditions | `Level.withdraw`, `Level.deposit` |
| formulas of one sign need no bridge | `Form.OneSign`, `Level.positive`, `Level.negative` |
| the claims at another knowledge | `Strategy.changeKnowledge` |
| at a global knowledge, the view is the reading there | `Strategy.view_changeKnowledge` |
| the reading of a formula of one sign is monotone in the knowledge | `Level.eval_mono` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l a m x

/-! ## Directions -/

/-- A direction in which a formula is read. -/
inductive Direction where
  /-- Outward: what is obtained from the reading, for instance after the formula is taken out of
  an invariant. -/
  | out
  /-- Inward: what suffices to give the reading, for instance to put the formula into an
  invariant. -/
  | into

namespace Direction

/-- The opposite direction: the direction on the left of a wand. -/
def flip : Direction → Direction
  | out => into
  | into => out

/-- The entailment in a direction between a reading `P` and a view `Q`: `P ⊢ Q` outward,
`Q ⊢ P` inward. -/
def Entails {PROP : Type _} [BI PROP] : Direction → PROP → PROP → Prop
  | out, P, Q => P ⊢ Q
  | into, P, Q => Q ⊢ P

end Direction

open Direction (out into)

/-! ## Formulas of one sign -/

/-- **A formula of one sign** in a direction: outward, every call leaf is in a positive
position; inward, every one is in a negative position. The postconditions of the calls are
checked too. A formula with no call leaf has both signs. -/
def Form.OneSign {Mask : Type m} {Expr Val : Type l} {A : Type a} {Code : Type l}
    {El : Type x → Code → Type x} {X : Type x} :
    Direction → Form Mask Expr Val A Code El X → Prop
  | _, .native _ | _, .fact _ | _, .ghost _ _ => True
  | d, .sep p q | d, .disj p q => Form.OneSign d p ∧ Form.OneSign d q
  | d, .wand p q => Form.OneSign d.flip p ∧ Form.OneSign d q
  | d, .box p => Form.OneSign d p
  | d, .«forall» _ p | d, .«exists» _ p => ∀ x, Form.OneSign d (p x)
  | d, .call _ _ Q => d = out ∧ ∀ v, Form.OneSign d (Q v)

section
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {A : Type a} {Code : Type l}
  {El : Type (max u v l a) → Code → Type (max u v l a)}
  {B : Type (max v l a)} [UCMRA B] {GF : Type (max u v l a) → Type (max u v l a)}
  [∀ X, UCMRA (GF X)]
  {r : I}

set_option hygiene false in
/-- The formulas of the rank `r`. -/
local notation "Fm" => Form Mask Expr Val A Code El (Carrier B GF r)

set_option hygiene false in
/-- The claims of the rank `r`. -/
local notation "Cl" => Claim Mask Expr Val A Code El (Carrier B GF r)

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF

/-! ## Strategies, views and soundness -/

/-- **A strategy at the knowledge `G`**: a reading of a call leaf in each direction from the view
of its postcondition, the condition that the reading needs, and its soundness at the leaf. -/
structure Strategy (L : Level Mask Expr Val A Code El B GF r) (G : Know) where
  /-- The reading of the claim `c` in the direction `d`, where `Φ` is the view of its
  postcondition. -/
  read : Direction → Cl → (Val → IProp I B GF) → IProp I B GF
  /-- The condition that the reading of the claim `c` in the direction `d` needs. -/
  need : Direction → Cl → Prop
  /-- **Soundness at the leaf**: if the condition holds and the view `Φ` of the postcondition is
  sound in the direction, so is the reading of the claim at `G`. -/
  sound_call : ∀ d c Φ, need d c → (∀ v, d.Entails (L.eval G (c.post v)) (Φ v)) →
    d.Entails (G c) (read d c Φ)

namespace Strategy
variable {L : Level Mask Expr Val A Code El B GF r} {G : Know} (s : Strategy L G)

/-- **The view of a formula** under the strategy `s` in the direction `d`: a call leaf is read by
the strategy in the direction of its position, a native leaf is lifted, a ghost leaf is read by
the level and never rewritten, and the connectives are themselves; the left of a wand has the
opposite direction. -/
def view (d : Direction) : Fm → IProp I B GF
  | .native p => lift r p
  | .fact p => iprop(⌜p⌝)
  | .sep p q => iprop(view d p ∗ view d q)
  | .wand p q => iprop(view d.flip p -∗ view d q)
  | .disj p q => iprop(view d p ∨ view d q)
  | .box p => iprop(□ view d p)
  | .«forall» _ p => iprop(∀ x, view d (p x))
  | .«exists» _ p => iprop(∃ x, view d (p x))
  | .ghost a p => L.ghost a p
  | .call E e Q => s.read d ⟨E, e, Q⟩ (fun v => view d (Q v))

/-- **The obligations of a view**: the condition of the strategy at every call leaf, in the
direction of its position, the call leaves of the postconditions included. -/
def Obligations (d : Direction) : Fm → Prop
  | .native _ | .fact _ | .ghost _ _ => True
  | .sep p q | .disj p q => Obligations d p ∧ Obligations d q
  | .wand p q => Obligations d.flip p ∧ Obligations d q
  | .box p => Obligations d p
  | .«forall» _ p | .«exists» _ p => ∀ x, Obligations d (p x)
  | .call E e Q => s.need d ⟨E, e, Q⟩ ∧ ∀ v, Obligations d (Q v)

/-- The obligations hold when the condition of the strategy holds at every claim. -/
theorem obligations_of_need (h : ∀ d c, s.need d c) (d : Direction) (p : Fm) :
    s.Obligations d p := by
  induction p generalizing d with
  | native _ | fact _ | ghost _ _ _ => trivial
  | sep _ _ ih jh | disj _ _ ih jh => exact ⟨ih d, jh d⟩
  | wand _ _ ih jh => exact ⟨ih d.flip, jh d⟩
  | box _ ih => exact ih d
  | «forall» _ _ ih | «exists» _ _ ih => exact fun x => ih x d
  | call _ _ _ ih => exact ⟨h d _, fun v => ih v d⟩

/-- The obligations of a formula of one sign hold when the condition of the strategy holds
outward at every claim. -/
theorem obligations_of_oneSign (h : ∀ c, s.need out c) (d : Direction) (p : Fm)
    (hp : p.OneSign d) : s.Obligations d p := by
  induction p generalizing d with
  | native _ | fact _ | ghost _ _ _ => trivial
  | sep _ _ ih jh | disj _ _ ih jh => exact ⟨ih d hp.1, jh d hp.2⟩
  | wand _ _ ih jh => exact ⟨ih d.flip hp.1, jh d hp.2⟩
  | box _ ih => exact ih d hp
  | «forall» _ _ ih | «exists» _ _ ih => exact fun x => ih x d (hp x)
  | call E e Q ih => exact ⟨hp.1 ▸ h ⟨E, e, Q⟩, fun v => ih v d (hp.2 v)⟩

variable [InvIn GF (Form Mask Expr Val A Code El)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]

/-- **Soundness of the views.** At a global knowledge `G`, when the obligations of the view hold,
the reading of a formula entails its outward view and is entailed by its inward view. A call leaf
reads as its claim (`Level.read_call`), where the strategy is sound; a ghost leaf is the same on
both sides. -/
theorem sound {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]
    (hG : L.Global G) (d : Direction) (p : Fm) (ok : s.Obligations d p) :
    d.Entails (L.eval G p) (s.view d p) := by
  induction p generalizing d with
  | native _ | fact _ | ghost _ _ _ => cases d <;> exact BI.entails_refl
  | sep p q ih jh =>
    cases d
    · exact sep_mono (ih out ok.1) (jh out ok.2)
    · exact sep_mono (ih into ok.1) (jh into ok.2)
  | wand p q ih jh =>
    cases d
    · exact wand_mono (ih into ok.1) (jh out ok.2)
    · exact wand_mono (ih out ok.1) (jh into ok.2)
  | disj p q ih jh =>
    cases d
    · exact or_mono (ih out ok.1) (jh out ok.2)
    · exact or_mono (ih into ok.1) (jh into ok.2)
  | box p ih =>
    cases d
    · exact intuitionistically_mono (ih out ok)
    · exact intuitionistically_mono (ih into ok)
  | «forall» t p ih =>
    cases d
    · exact forall_mono fun x => ih x out (ok x)
    · exact forall_mono fun x => ih x into (ok x)
  | «exists» t p ih =>
    cases d
    · exact exists_mono fun x => ih x out (ok x)
    · exact exists_mono fun x => ih x into (ok x)
  | call E e Q ih =>
    rw [show L.eval G (.call E e Q) = G ⟨E, e, Q⟩ from L.read_call hG ⟨E, e, Q⟩]
    exact s.sound_call d ⟨E, e, Q⟩ _ ok.1 fun v => ih v d (ok.2 v)

end Strategy

/-! ## A sufficient requirement for the negative calls -/

variable [InvIn GF (Form Mask Expr Val A Code El)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]

namespace Strategy
variable {L : Level Mask Expr Val A Code El B GF r}

/-- **A sufficient requirement** `D` for the known claims: outward a call reads as the weakest
precondition at what is known of its expression, with the view of its postcondition (a known
claim runs, `Level.run`); inward it reads as `D c`, and keeps its own postcondition. No
condition is needed. -/
def adapt (D : Know) (h : ∀ c, D c ⊢ L.known c) : Strategy L L.known where
  read
    | .out, c, Φ => L.wp c.mask c.expr Φ
    | .into, c, _ => D c
  need _ _ := True
  sound_call d c _ _ ih := by
    cases d
    · exact (L.run c).trans (pwp_mono ih)
    · exact h c

end Strategy

namespace Level
variable (L : Level Mask Expr Val A Code El B GF r)

/-- **A sufficient requirement bounds the reading at what is known**, with no condition: the
inward view, where every negative call is the weakest precondition at what is known and every
positive call is a requirement `D c`, gives the reading; the reading gives the outward view,
where every positive call is the weakest precondition at what is known and every negative call
is `D c`. -/
theorem bounds {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]
    (D : Know) (h : ∀ c, D c ⊢ L.known c) (p : Fm) :
    ((Strategy.adapt D h).view into p ⊢ L.eval L.known p) ∧
      (L.eval L.known p ⊢ (Strategy.adapt D h).view out p) :=
  ⟨(Strategy.adapt D h).sound L.global_known into p
      ((Strategy.adapt D h).obligations_of_need (fun _ _ => trivial) _ _),
    (Strategy.adapt D h).sound L.global_known out p
      ((Strategy.adapt D h).obligations_of_need (fun _ _ => trivial) _ _)⟩

end Level

/-! ## Every call as its weakest precondition at what is known -/

/-- **The bridge of a claim**: its weakest precondition at what is known, at its own
postcondition read at what is known, gives the known claim. That weakest precondition is the
plain weakest precondition of the claim at what is known (`Level.plain_eq_wp`), so a bridge is
the converse of `Claims.known_pwp`: the bridge that `Claims.stable_call` gives when the worlds
and the postconditions at the global knowledges are stable, and that `Claims.mixed_intro_plain`
asks for on its output. It fails in general
(`NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnown.lean`). -/
abbrev Level.Bridge (L : Level Mask Expr Val A Code El B GF r) (c : Cl) : Prop :=
  L.wp c.mask c.expr (fun v => L.eval L.known (c.post v)) ⊢ L.known c

/-- **Every call as its weakest precondition at what is known**, in both directions, with the
view of its postcondition. Outward no condition is needed (a known claim runs, `Level.run`);
inward the claim needs a bridge (`Level.Bridge`), at its own postcondition only: the call leaves
of the postcondition have obligations of their own. -/
def Strategy.wp (L : Level Mask Expr Val A Code El B GF r) : Strategy L L.known where
  read _ c Φ := L.wp c.mask c.expr Φ
  need
    | .out, _ => True
    | .into, c => L.Bridge c
  sound_call d c _ h ih := by
    cases d
    · exact (L.run c).trans (pwp_mono ih)
    · exact (pwp_mono ih).trans h

namespace Level
variable (L : Level Mask Expr Val A Code El B GF r)

/-- **The view by weakest preconditions at what is known**: every call leaf of the formula, the
call leaves of the postconditions included, is the weakest precondition at what is known of its
expression. -/
abbrev wpView (p : Fm) : IProp I B GF := (Strategy.wp L).view out p

/-- **The view by weakest preconditions is the same in both directions**: the reading of a call
by `Strategy.wp` does not depend on the direction. -/
theorem direction_independent (d : Direction) (p : Fm) :
    (Strategy.wp L).view d p = L.wpView p := by
  unfold wpView
  induction p generalizing d with
  | native _ | fact _ | ghost _ _ _ => rfl
  | sep p q ih jh | disj p q ih jh => rw [Strategy.view, Strategy.view, ih d, jh d]
  | wand p q ih jh => rw [Strategy.view, Strategy.view, ih d.flip, ih out.flip, jh d]
  | box p ih => rw [Strategy.view, Strategy.view, ih d]
  | «forall» t p ih | «exists» t p ih =>
    have e : (fun x => (Strategy.wp L).view d (p x)) = fun x => (Strategy.wp L).view out (p x) :=
      funext fun x => ih x d
    rw [Strategy.view, Strategy.view, e]
  | call E e Q ih =>
    have h : (fun v => (Strategy.wp L).view d (Q v)) = fun v => (Strategy.wp L).view out (Q v) :=
      funext fun v => ih v d
    rw [Strategy.view, Strategy.view, h]
    rfl

/-- **Withdraw**: the reading at what is known gives the view by weakest preconditions, when the
obligations hold outward, that is when every call in a negative position has a bridge. -/
theorem withdraw {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]
    (p : Fm) (h : (Strategy.wp L).Obligations out p) :
    L.eval L.known p ⊢ L.wpView p :=
  (Strategy.wp L).sound L.global_known out p h

/-- **Deposit**: the view by weakest preconditions gives the reading at what is known, when the
obligations hold inward, that is when every call in a positive position has a bridge. -/
theorem deposit {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]
    (p : Fm) (h : (Strategy.wp L).Obligations into p) :
    L.wpView p ⊢ L.eval L.known p :=
  L.direction_independent into p ▸ (Strategy.wp L).sound L.global_known into p h

/-- **A positive formula needs no bridge**: when every call leaf is in a positive position, the
reading at what is known gives the view by weakest preconditions. -/
theorem positive {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]
    (p : Fm) (h : p.OneSign out) : L.eval L.known p ⊢ L.wpView p :=
  L.withdraw p ((Strategy.wp L).obligations_of_oneSign (fun _ => trivial) _ _ h)

/-- **A negative formula needs no bridge**: when every call leaf is in a negative position, the
view by weakest preconditions gives the reading at what is known. -/
theorem negative {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]
    (p : Fm) (h : p.OneSign into) : L.wpView p ⊢ L.eval L.known p :=
  L.deposit p ((Strategy.wp L).obligations_of_oneSign (fun _ => trivial) _ _ h)

end Level

/-! ## Another knowledge -/

namespace Strategy
variable {L : Level Mask Expr Val A Code El B GF r}

/-- **The claims at another knowledge** `H`: every call reads as its claim at `H`, when the
claim at `G` and the claim at `H` compare in the direction. Only the claims of the call leaves
are compared: inside a claim, its postcondition is read at the knowledge that holds it. -/
def changeKnowledge (G H : Know) : Strategy L G where
  read _ c _ := H c
  need d c := d.Entails (G c) (H c)
  sound_call _ _ _ h _ := h

/-- **At a global knowledge `H`, the view by the claims at `H` is the reading at `H`**: a call
leaf reads at `H` as its claim (`Level.read_call`). -/
theorem view_changeKnowledge {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]
    {G H : Know} (hH : L.Global H) (d : Direction) (p : Fm) :
    (changeKnowledge (L := L) G H).view d p = L.eval H p := by
  induction p generalizing d with
  | native _ | fact _ | ghost _ _ _ => rfl
  | sep p q ih jh | disj p q ih jh => rw [view, Level.eval, ih d, jh d]
  | wand p q ih jh => rw [view, Level.eval, ih d.flip, jh d]
  | box p ih => rw [view, Level.eval, ih d]
  | «forall» t p ih | «exists» t p ih =>
    have e : (fun x => (changeKnowledge (L := L) G H).view d (p x)) = fun x => L.eval H (p x) :=
      funext fun x => ih x d
    rw [view, Level.eval, e]
  | call E e Q _ => exact (L.read_call hH ⟨E, e, Q⟩).symm

end Strategy

namespace Level
variable (L : Level Mask Expr Val A Code El B GF r)

/-- **The reading of a formula of one sign is monotone in the knowledge.** Between two global
knowledges `G` and `H`, with `G c ⊢ H c` at every claim, the reading at `G` of a formula whose
calls are all positive entails its reading at `H`, and the reading at `H` of a formula whose calls
are all negative entails its reading at `G`. -/
theorem eval_mono {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]
    {G H : Know} (hG : L.Global G) (hH : L.Global H) (le : ∀ c, G c ⊢ H c)
    (d : Direction) (p : Fm) (h : p.OneSign d) : d.Entails (L.eval G p) (L.eval H p) := by
  rw [← Strategy.view_changeKnowledge (G := G) hH d p]
  exact (Strategy.changeKnowledge G H).sound hG d p
    ((Strategy.changeKnowledge G H).obligations_of_oneSign le _ _ h)

end Level

end

end Formula
end NoStepIndex

end

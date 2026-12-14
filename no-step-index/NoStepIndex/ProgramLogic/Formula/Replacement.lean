import NoStepIndex.ProgramLogic.Formula.Invariants
import NoStepIndex.ProgramLogic.Formula.Binders
import NoStepIndex.ProgramLogic.Knowledge.Replacement

/-! # Replacement for codes

Replacement (`NoStepIndex/ProgramLogic/Knowledge/Replacement.lean`) applied to the codes of a
level (`NoStepIndex/ProgramLogic/Formula/Code.lean`). The meaning of a code `p` is a predicate of
the knowledge (`p.pred`), so `Moves s p.pred` says which knowledge may replace another in it,
along a polarity `s` over the claims of the level. Replacement is a judgment outside the syntax: a
code is interpreted whether or not its meaning moves, and moving it neither proves it nor
introduces a claim. The rules below are the rules of that file at the meanings that the
constructors compute, one per constructor, so that a user composes them along the shape of a code
without naming a predicate.

* A native leaf and a fact move along every polarity (`Encoded.moves_native`,
  `Encoded.moves_fact`), and so does **the handle of a code, whatever its child**
  (`Encoded.moves_inv`): it observes the formula of the child and not its meaning
  (`handlesAlgebra`, `NoStepIndex/ProgramLogic/Formula/Invariants.lean`), so its meaning does not
  depend on the knowledge.
* A call leaf moves along a polarity where its claim is positive (`Encoded.moves_call`).
* The connectives move where their children do, the left of a wand along the flipped polarity
  (`Encoded.moves_sep`, `Encoded.moves_wand`, `Encoded.moves_disj`, `Encoded.moves_box`); the
  quantifiers where their bodies do at every element (`Encoded.moves_forall`,
  `Encoded.moves_exists`, and over a type of data `Encoded.moves_forallData`,
  `Encoded.moves_existsData`); a finite separating conjunction where every code of the list
  does (`Encoded.moves_bigSep`); guarded claims chosen at the call and a cell of claims where
  their claims are positive (`Encoded.moves_lateChoice`, `Encoded.moves_cell`); and a code with
  its meaning stated where the code does (`Encoded.moves_stated`).

**The reading.** At a global knowledge the formula of a code reads as its meaning
(`Encoded.read`). So when the meaning of a code moves along `s`, its reading moves between two
global knowledges related along `s` (`Encoded.move_read`).

**Withdraw and deposit at a level.** The plain weakest precondition at what is known of a claim
of a level (`Level.plainWp`) is the weakest precondition at what is known of its expression, at
its mask, with its postcondition read at what is known (`Level.plain_eq_wp`); at the claim of a
family of codes, the postcondition is their meanings at what is known (`Encoded.plainWp_claim`).
`Claims.withdraw` and `Claims.deposit` at the claims of the level are stated on the meaning of a
code that moves along `s`:

| Rule | Statement | Bridges |
|---|---|---|
| `Level.withdraw` | `p.pred L.known ⊢ p.pred L.plainWp` | at the negative claims |
| `Level.deposit` | `p.pred L.plainWp ⊢ p.pred L.known` | at the positive claims |
| `Level.positive` | `p.pred L.known ⊢ p.pred L.plainWp` | none: no negative claim |
| `Level.negative` | `p.pred L.plainWp ⊢ p.pred L.known` | none: no positive claim |

A *bridge* at a claim `c` is `L.plainWp c ⊢ L.known c`. The converse needs nothing: a known
claim runs (`Level.run`). Where the bridges hold under a persistent context `□ Q`, what is known
and the plain weakest preconditions are related along `s` under it (`Level.rel_withdraw`,
`Level.rel_deposit`), and the meaning of a code that moves along `s` is applied to the relation:
`hp (L.rel_withdraw bridge)` is `□ Q ∗ p.pred L.known ⊢ p.pred L.plainWp`.

**Postconditions.** Replacement does not walk into the postcondition of a call leaf: the claim
is replaced as a whole, and its postcondition is read at what is known when the claim runs
(`Level.run`, `Encoded.execute`). A claim returned by a claim is still a known claim after the
move, in the postcondition of the weakest precondition at what is known; it is replaced by a
second move after the run (`NoStepIndex/Examples/ProgramLogic/Formula/Decorator.lean`).

| Statement | Here |
|---|---|
| a native leaf, a call leaf where its claim is positive | `Encoded.moves_native`, `moves_call` |
| the handle of a code, whatever its child | `Encoded.moves_inv` |
| a fact, `∗`, `∨`, `□` | `Encoded.moves_fact`, `moves_sep`, `moves_disj`, `moves_box` |
| a wand, its left side along the flipped polarity | `Encoded.moves_wand` |
| the quantifiers over a binder code | `Encoded.moves_forall`, `moves_exists` |
| the quantifiers over a type of data | `Encoded.moves_forallData`, `moves_existsData` |
| the derived codes | `Encoded.moves_bigSep`, `moves_lateChoice`, `moves_cell` |
| a code with its meaning stated | `Encoded.moves_stated` |
| the reading moves between global knowledges | `Encoded.move_read` |
| the plain weakest precondition at what is known | `Level.plainWp` |
| the same, at the claim of a family of codes | `Encoded.plainWp_claim` |
| withdraw and deposit the meaning of a code | `Level.withdraw`, `Level.deposit` |
| the same under a persistent context, as relations | `Level.rel_withdraw`, `Level.rel_deposit` |
| the same, with no bridge | `Level.positive`, `Level.negative` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l d

section
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {r : I}

set_option hygiene false in
/-- The claims of the rank `r`. -/
local notation "Cl" => Claim Mask Expr Val S (Carrier B GF r)

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF

/-! ## Leaves, and the handle of a code -/

namespace Encoded
variable {L : Level Mask Expr Val S B GF r} {s : Polarity Cl}

/-- **A native leaf** moves along every polarity: its meaning does not depend on the knowledge. -/
theorem moves_native (R : IProp I B GF) (hR : Fits r R) : Moves s (native (L := L) R hR).pred :=
  Moves.const R

/-- **A call leaf** moves along a polarity where its claim is positive. -/
theorem moves_call {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)] {c : Cl}
    (hc : s.pos c) : Moves s (call (L := L) c).pred :=
  Moves.claim hc

/-- **A code with its meaning stated** moves where the code does. -/
theorem moves_stated {p : Encoded L} {P : Know → IProp I B GF} {h : p.pred = P}
    (hp : Moves s p.pred) : Moves s (p.stated P h).pred :=
  h ▸ hp

/-- **The reading moves between global knowledges.** When the meaning of a code moves along `s`,
its reading at a global knowledge `G` gives its reading at a global knowledge `G'` related to `G`
along `s` under the context `□ Q`: at a global knowledge the reading is the meaning. -/
theorem move_read {p : Encoded L} (hp : Moves s p.pred) {Q : IProp I B GF} {G G' : Know}
    (hG : L.Global G) (hG' : L.Global G') (h : s.Rel Q G G') :
    iprop(□ Q ∗ L.eval G p.form) ⊢ L.eval G' p.form := by
  rw [p.read G hG, p.read G' hG']
  exact hp h

end Encoded

/-- **The handle of a code moves along every polarity, whatever its child**: it observes the formula
of the child and not its meaning, so its meaning does not depend on the knowledge. -/
theorem Encoded.moves_inv {L : Level Mask Expr Val S B GF r} [Handles L] {s : Polarity Cl}
    (p : Encoded L) (N : Name → Prop) : Moves s (p.inv N).pred :=
  Moves.const _

/-! ## The connectives and the derived codes -/

section Logic
variable {Code : Type (max u v l)} {El : Type (max u v l) → Code → Type (max u v l)}
  {L : Level Mask Expr Val S B GF r} [Connectives L El] {s : Polarity Cl}

namespace Encoded

/-- **A fact** moves along every polarity. -/
theorem moves_fact (φ : Prop) : Moves s (fact (L := L) φ).pred :=
  Moves.pure φ

/-- **A separating conjunction** moves where both sides move. -/
theorem moves_sep {p q : Encoded L} (hp : Moves s p.pred) (hq : Moves s q.pred) :
    Moves s (p.sep q).pred :=
  Moves.sep hp hq

/-- **A wand** moves where its right side moves and its left side moves along the flipped
polarity. -/
theorem moves_wand {p q : Encoded L} (hp : Moves s.flip p.pred) (hq : Moves s q.pred) :
    Moves s (p.wand q).pred :=
  Moves.wand hp hq

/-- **A disjunction** moves where both sides move. -/
theorem moves_disj {p q : Encoded L} (hp : Moves s p.pred) (hq : Moves s q.pred) :
    Moves s (p.disj q).pred :=
  Moves.or hp hq

/-- **The persistence modality** moves where its body moves. -/
theorem moves_box {p : Encoded L} (hp : Moves s p.pred) : Moves s p.box.pred :=
  Moves.intuitionistically hp

/-- **A universal quantifier** over a binder code moves where its body moves at every element. -/
theorem moves_forall {t : Code} {p : El (Carrier B GF r) t → Encoded L}
    (hp : ∀ x, Moves s (p x).pred) : Moves s («forall» t p).pred :=
  Moves.forall hp

/-- **An existential quantifier** over a binder code moves where its body moves at every
element. -/
theorem moves_exists {t : Code} {p : El (Carrier B GF r) t → Encoded L}
    (hp : ∀ x, Moves s (p x).pred) : Moves s («exists» t p).pred :=
  Moves.exists hp

/-- **A finite separating conjunction** moves where every code of the list moves. -/
theorem moves_bigSep {α : Type _} {p : α → Encoded L} {xs : List α}
    (hp : ∀ x ∈ xs, Moves s (p x).pred) : Moves s (bigSep p xs).pred := by
  induction xs with
  | nil => exact moves_native _ _
  | cons x xs ih =>
    exact moves_sep (hp x List.mem_cons_self) (ih fun y hy => hp y (List.mem_cons_of_mem x hy))

section Call
variable {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]

/-- **Guarded claims chosen at the call** move along a polarity where all their claims are
positive. -/
theorem moves_lateChoice {t : Code} {R : El (Carrier B GF r) t → IProp I B GF}
    {hR : ∀ x, Fits r (R x)} {c : El (Carrier B GF r) t → Cl} (hc : ∀ x, s.pos (c x)) :
    Moves s (lateChoice (L := L) t R hR c).pred :=
  moves_forall fun x => moves_wand (moves_native _ _) (moves_call (hc x))

/-- **A cell of claims** moves along a polarity where all its claims are positive. -/
theorem moves_cell {t n : Code} {R : El (Carrier B GF r) t → IProp I B GF}
    {hR : ∀ f, Fits r (R f)} {c : El (Carrier B GF r) t → El (Carrier B GF r) n → Cl}
    (hc : ∀ f m, s.pos (c f m)) : Moves s (cell (L := L) t n R hR c).pred :=
  moves_exists fun f =>
    moves_sep (moves_native _ _) (moves_box (moves_forall fun m => moves_call (hc f m)))

end Call

end Encoded

end Logic

/-! ## Withdraw and deposit at a level -/

section Level
variable (L : Level Mask Expr Val S B GF r) {s : Polarity Cl}

/-- **The plain weakest precondition at what is known** of each claim of the level: the weakest
precondition at what is known of its expression, at its mask, with its postcondition read at
what is known. It is `Claims.plain` at the claims of the level (`Level.plain_eq_wp`). -/
abbrev Level.plainWp (c : Cl) : IProp I B GF :=
  L.wp c.mask c.expr (fun v => L.eval L.known (c.post v))

/-- **At the claim of a family of codes**, the plain weakest precondition at what is known has
the meanings of the codes at what is known as its postcondition. -/
theorem Encoded.plainWp_claim {L : Level Mask Expr Val S B GF r} (E : Mask) (e : Expr)
    (p : Val → Encoded L) :
    L.plainWp (Encoded.claim E e p) = L.wp E e (fun v => (p v).pred L.known) :=
  congrArg (L.wp E e) (funext fun v => (p v).read_known)

/-- **The relation of a withdrawal** at a level: what is known and the plain weakest
preconditions at what is known are related along `s`, under a context `□ Q` that gives a bridge
at every negative claim (`Claims.rel_withdraw`). The meaning of a code that moves along `s`,
applied to it, gives `□ Q ∗ p.pred L.known ⊢ p.pred L.plainWp`. -/
theorem Level.rel_withdraw {Q : IProp I B GF}
    (bridge : ∀ c, s.neg c → iprop(□ Q ∗ L.plainWp c) ⊢ L.known c) :
    s.Rel Q L.known L.plainWp :=
  Claims.rel_withdraw (A := L.claims) (S := L.domain) bridge

/-- **The relation of a deposit** at a level: the plain weakest preconditions at what is known
and what is known are related along `s`, under a context `□ Q` that gives a bridge at every
positive claim (`Claims.rel_deposit`). -/
theorem Level.rel_deposit {Q : IProp I B GF}
    (bridge : ∀ c, s.pos c → iprop(□ Q ∗ L.plainWp c) ⊢ L.known c) :
    s.Rel Q L.plainWp L.known :=
  Claims.rel_deposit (A := L.claims) (S := L.domain) bridge

/-- **Withdraw.** The meaning of a code that moves along `s`, at what is known, gives itself at
the plain weakest preconditions at what is known, given a bridge at every negative claim
(`Claims.withdraw`). -/
theorem Level.withdraw (p : Encoded L) (hp : Moves s p.pred)
    (bridge : ∀ c, s.neg c → L.plainWp c ⊢ L.known c) :
    p.pred L.known ⊢ p.pred L.plainWp :=
  Claims.withdraw (A := L.claims) (S := L.domain) hp bridge

/-- **Deposit.** The meaning of a code that moves along `s`, at the plain weakest preconditions
at what is known, gives itself at what is known, given a bridge at every positive claim
(`Claims.deposit`). -/
theorem Level.deposit (p : Encoded L) (hp : Moves s p.pred)
    (bridge : ∀ c, s.pos c → L.plainWp c ⊢ L.known c) :
    p.pred L.plainWp ⊢ p.pred L.known :=
  Claims.deposit (A := L.claims) (S := L.domain) hp bridge

/-- **A code with no negative claim is withdrawn with no bridge**: its meaning at what is known
gives itself at the plain weakest preconditions at what is known (`Claims.positive`). -/
theorem Level.positive (p : Encoded L) (hp : Moves s p.pred) (h : ∀ c, ¬ s.neg c) :
    p.pred L.known ⊢ p.pred L.plainWp :=
  Claims.positive (A := L.claims) (S := L.domain) hp h

/-- **A code with no positive claim is deposited with no bridge**: its meaning at the plain
weakest preconditions at what is known gives itself at what is known (`Claims.negative`). -/
theorem Level.negative (p : Encoded L) (hp : Moves s p.pred) (h : ∀ c, ¬ s.pos c) :
    p.pred L.plainWp ⊢ p.pred L.known :=
  Claims.negative (A := L.claims) (S := L.domain) hp h

end Level

end

/-! ## The quantifiers over a type of data -/

section Data
variable {I : Type (d + 1)} [Rank I] {Mask : Type (d + 1)} {Expr Val : Type d}
  {S : Signature.{d + 1}} {B : Type d} [UCMRA B] {GF : Type (d + 1) → Type (d + 1)}
  [∀ X, UCMRA (GF X)] {r : I} {T : TyOps.{d}}
  {L : Level.{d + 1, d, d} Mask Expr Val S B GF r} [InvIn GF (Form Mask Expr Val S)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [Connectives L (Ty.El (T := T))] {s : Polarity (Claim Mask Expr Val S (Carrier B GF r))}

namespace Encoded

/-- **A universal quantifier over a type of data** moves where its body moves at every value. -/
theorem moves_forallData {V : Type d} {p : V → Encoded L} (hp : ∀ x, Moves s (p x).pred) :
    Moves s (forallData p).pred :=
  Moves.forall hp

/-- **An existential quantifier over a type of data** moves where its body moves at every
value. -/
theorem moves_existsData {V : Type d} {p : V → Encoded L} (hp : ∀ x, Moves s (p x).pred) :
    Moves s (existsData p).pred :=
  Moves.exists hp

end Encoded

end Data

end Formula
end NoStepIndex

end

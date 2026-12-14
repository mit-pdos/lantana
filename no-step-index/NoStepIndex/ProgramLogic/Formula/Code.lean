import NoStepIndex.ProgramLogic.Formula.Formula

/-! # Codes: a contract written once, as the proposition it means

A *code* of a proposition `P G`, parametric in the knowledge `G`, at a level `L`
(`Encoded L P`) is a formula with the proof that it reads as `P G` at every global knowledge `G`
(`NoStepIndex/ProgramLogic/Formula/Formula.lean`); at what is known in particular
(`Encoded.read_known`). The structure is named `Encoded` because `Code` names the binder codes of
the formulas. There is one constructor per connective and per leaf, each stated on the
proposition it means, so a contract is written once, as that proposition, and its formula and its
reading come with it. The user of a code works with `P`; the formula is seen only by the library.

* A native leaf codes any proposition that fits at the rank `r` (`Encoded.native`). A fact, the
  separating conjunction, the wand, the disjunction, the persistence modality and the two
  quantifiers over the elements of a binder code are coded by themselves (`Encoded.fact`,
  `Encoded.sep`, `Encoded.wand`, `Encoded.disj`, `Encoded.box`, `Encoded.forall`, `Encoded.exists`);
  finite separating conjunctions are derived (`Encoded.bigSep`).
* A ghost leaf codes its meaning at the level, about the formula of a code (`Encoded.ghost`); the
  meaning does not depend on the knowledge.
* A call leaf codes the claim at the knowledge (`Encoded.call`), when the program parameters fit
  below `Rank.succ r`: at a global knowledge the floor of the call disappears
  (`Level.read_call`).
* A claim whose postcondition is a family of codes (`Encoded.claim`) runs with the postcondition
  that the codes mean at what is known (`Encoded.execute`): a known claim gives the weakest
  precondition at what is known (`Level.run`), and the codes read their postconditions.

The derived codes of the examples are generic: a postcondition that returns a resource and
another claim (`Encoded.nested`), a family of guarded claims whose argument is chosen at the call
(`Encoded.lateChoice`), and a cell that holds a value next to a persistent family of claims about
it (`Encoded.cell`).

| Statement | Here |
|---|---|
| a code: a formula with its reading at every global knowledge | `Encoded`, `Encoded.read_known` |
| a native leaf, a fact | `Encoded.native`, `Encoded.fact` |
| the connectives | `Encoded.sep`, `Encoded.wand`, `Encoded.disj`, `Encoded.box` |
| the quantifiers over the elements of a binder code | `Encoded.forall`, `Encoded.exists` |
| finite separating conjunctions | `Encoded.bigSep` |
| a ghost leaf, a call leaf | `Encoded.ghost`, `Encoded.call` |
| the claim of a family of codes, and its run | `Encoded.claim`, `Encoded.execute` |
| a resource and a claim returned | `Encoded.nested` |
| guarded claims chosen at the call, a cell of claims | `Encoded.lateChoice`, `Encoded.cell` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l a

section
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {A : Type a} {Code : Type l}
  {El : Type (max u v l a) → Code → Type (max u v l a)}
  {B : Type (max v l a)} [UCMRA B] {GF : Type (max u v l a) → Type (max u v l a)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val A Code El)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {r : I}

set_option hygiene false in
/-- The formulas of the rank `r`. -/
local notation "Fm" => Form Mask Expr Val A Code El (Carrier B GF r)

set_option hygiene false in
/-- The claims of the rank `r`. -/
local notation "Cl" => Claim Mask Expr Val A Code El (Carrier B GF r)

set_option hygiene false in
/-- The propositions parametric in a knowledge of the rank `r`. -/
local notation "PredK" =>
  (Claim Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF) → IProp I B GF

/-- A code of `P` at the level `L`: a formula that reads as `P G` at every global knowledge
`G`. -/
structure Encoded (L : Level Mask Expr Val A Code El B GF r) (P : PredK) where
  /-- The formula. -/
  form : Fm
  /-- Its reading at every global knowledge. -/
  read : ∀ G, L.Global G → L.eval G form = P G

namespace Encoded
variable {L : Level Mask Expr Val A Code El B GF r} {P Q : PredK}

/-- The reading of a code at what is known. -/
theorem read_known (p : Encoded L P) : L.eval L.known p.form = P L.known :=
  p.read _ L.global_known

/-! ## Leaves and connectives -/

/-- **A native leaf**: any proposition that fits at the rank `r`, stored natively. -/
def native (R : IProp I B GF) (hR : Fits r R) : Encoded L (fun _ => R) where
  form := .native (repr r R)
  read _ _ := lift_repr hR

/-- A pure fact. -/
def fact (φ : Prop) : Encoded L (fun _ => iprop(⌜φ⌝)) where
  form := .fact φ
  read _ _ := rfl

/-- The separating conjunction. -/
def sep (p : Encoded L P) (q : Encoded L Q) : Encoded L (fun G => iprop(P G ∗ Q G)) where
  form := .sep p.form q.form
  read G h := by rw [Level.eval, p.read G h, q.read G h]

/-- The magic wand. -/
def wand (p : Encoded L P) (q : Encoded L Q) : Encoded L (fun G => iprop(P G -∗ Q G)) where
  form := .wand p.form q.form
  read G h := by rw [Level.eval, p.read G h, q.read G h]

/-- The disjunction. -/
def disj (p : Encoded L P) (q : Encoded L Q) : Encoded L (fun G => iprop(P G ∨ Q G)) where
  form := .disj p.form q.form
  read G h := by rw [Level.eval, p.read G h, q.read G h]

/-- The persistence modality. -/
def box (p : Encoded L P) : Encoded L (fun G => iprop(□ P G)) where
  form := .box p.form
  read G h := by rw [Level.eval, p.read G h]

/-- The universal quantifier over the elements of the binder code `t`. -/
def «forall» (t : Code) {P : El (Carrier B GF r) t → PredK} (p : ∀ x, Encoded L (P x)) :
    Encoded L (fun G => iprop(∀ x, P x G)) where
  form := .«forall» t fun x => (p x).form
  read G h := by
    have e : (fun x => L.eval G (p x).form) = fun x => P x G := funext fun x => (p x).read G h
    rw [Level.eval, e]

/-- The existential quantifier over the elements of the binder code `t`. -/
def «exists» (t : Code) {P : El (Carrier B GF r) t → PredK} (p : ∀ x, Encoded L (P x)) :
    Encoded L (fun G => iprop(∃ x, P x G)) where
  form := .«exists» t fun x => (p x).form
  read G h := by
    have e : (fun x => L.eval G (p x).form) = fun x => P x G := funext fun x => (p x).read G h
    rw [Level.eval, e]

/-- **A ghost leaf**: the ghost state `a` about the formula of the code `p`, read by the level.
Its meaning does not depend on the knowledge. -/
def ghost (a : A) (p : Encoded L P) : Encoded L (fun _ => L.ghost a p.form) where
  form := .ghost a p.form
  read _ _ := rfl

/-- **A call leaf**: the claim `c` at the knowledge, when the program parameters fit below
`Rank.succ r`. -/
def call {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)] (c : Cl) :
    Encoded L (fun G => G c) where
  form := .call c.mask c.expr c.post
  read _ h := L.read_call h c

/-- Finite separating conjunctions, derived: no connective is added. -/
def bigSep {α : Type _} (P : α → PredK) (p : ∀ x, Encoded L (P x)) :
    ∀ xs : List α, Encoded L (fun G => iprop([∗list] x ∈ xs, P x G))
  | [] => native _ (fits_emp r)
  | x :: xs => (p x).sep (bigSep P p xs)

/-! ## The claim of a family of codes -/

/-- The claim about the expression `e` at the mask `E` whose postcondition is the family of
codes `p`: the claim keeps the formulas, and the codes keep their readings. -/
abbrev claim (E : Mask) (e : Expr) {R : Val → PredK} (p : ∀ v, Encoded L (R v)) : Cl :=
  ⟨E, e, fun v => (p v).form⟩

/-- **The claim of a family of codes runs** with the postcondition that the codes mean at what is
known. -/
theorem execute (E : Mask) (e : Expr) {R : Val → PredK} (p : ∀ v, Encoded L (R v)) :
    L.known (claim E e p) ⊢ L.wp E e (fun v => R v L.known) := by
  have h : (fun v => L.eval L.known ((claim E e p).post v)) = fun v => R v L.known :=
    funext fun v => (p v).read_known
  rw [← h]
  exact L.run _

/-! ## Derived codes -/

section Call
variable {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)]

/-- **A resource and a claim returned.** The claim whose postcondition is a native resource `R v`
next to the claim `c v` runs with the postcondition `R v` next to the known claim `c v`. -/
theorem nested (E : Mask) (e : Expr) (c : Val → Cl) (R : Val → IProp I B GF)
    (hR : ∀ v, Fits r (R v)) :
    L.known (claim E e (R := fun v G => iprop(R v ∗ G (c v)))
      (fun v => (native (L := L) _ (hR v)).sep (call (c v)))) ⊢
      L.wp E e (fun v => iprop(R v ∗ L.known (c v))) :=
  execute E e (R := fun v G => iprop(R v ∗ G (c v)))
    (fun v => (native _ (hR v)).sep (call (c v)))

/-- **Guarded claims chosen at the call**: for every element `x` of the code `t`, the native
precondition `R x` gives the claim `c x`. The argument is chosen when the claim is used. -/
def lateChoice (t : Code) (R : El (Carrier B GF r) t → IProp I B GF) (hR : ∀ x, Fits r (R x))
    (c : El (Carrier B GF r) t → Cl) :
    Encoded L (fun G => iprop(∀ x, R x -∗ G (c x))) :=
  «forall» t (P := fun x G => iprop(R x -∗ G (c x))) fun x => (native _ (hR x)).wand (call (c x))

/-- **A cell of claims**: some element `f` of the code `t` with the native resource `R f`, next to
the persistent family of the claims `c f m` over the elements `m` of the code `n`. -/
def cell (t n : Code) (R : El (Carrier B GF r) t → IProp I B GF) (hR : ∀ f, Fits r (R f))
    (c : El (Carrier B GF r) t → El (Carrier B GF r) n → Cl) :
    Encoded L (fun G => iprop(∃ f, R f ∗ □ (∀ m, G (c f m)))) :=
  «exists» t (P := fun f G => iprop(R f ∗ □ (∀ m, G (c f m)))) fun f =>
    (native _ (hR f)).sep («forall» n (P := fun m G => G (c f m)) fun m => call (c f m)).box

end Call

end Encoded

end

end Formula
end NoStepIndex

end

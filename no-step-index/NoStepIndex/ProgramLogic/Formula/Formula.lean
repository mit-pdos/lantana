import NoStepIndex.ProgramLogic.Combined.Claims
import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.Model.InvTower.WorldOrder

/-! # Formulas: one language for the contracts of a rank

The contracts of a rank `r` are written in one formula language, above the combination of the two
foundations (`docs/two-foundations.md`, §4). A formula (`Form`) has the connectives of the logic
and three kinds of leaves: a *native* leaf is a proposition of the rank, stored as an element of
the carrier of rank `r`; a *ghost* leaf is ghost state about a formula, taken as a name; a *call*
leaf is a claim, read at the knowledge. A claim (`Claim`) is a mask, an expression and a
postcondition formula. The signature of the world is the formulas themselves: the names of every
rank are formulas (`InvIn GF (Form Mask Expr Val A Code El)`), and a knowledge is a family over the
claims.

The syntax names no ghost state and no set of names: `Mask` and `A` are types of codes, and a
*level* (`Level`) says what they mean at the rank `r`. A ghost leaf means a proposition that fits
at `Rank.succ r`, a mask a set of names below `Rank.succ r`, and the names of the other ranks are
read by `rest`. One choice of ghost leaves is given in its own file
(`NoStepIndex/ProgramLogic/Formula/Invariants.lean`). The binders range over the codes `Code`,
decoded by `El` at the carrier; a code may decode to the carrier itself, so a formula may
quantify over propositions of rank `r` stored natively.

For a level `L` at the rank `r` and a knowledge `G`:

* `L.eval G` reads a formula: a native leaf `p` is `lift r p`, a ghost leaf is `L.ghost`, a call
  leaf `call E e Q` is the claim `⟨E, e, Q⟩` at `G` floored at `Rank.succ r`, and the connectives
  are themselves. The floor makes the reading fit at `Rank.succ r` at every knowledge
  (`Level.fits_eval`), so the decoder of the names (`Level.interp`: `L.eval G` at the rank `r`,
  `L.rest` at the other ranks) is stratified at every knowledge (`Level.stratified`).
* The claims of the level (`Level.claims`) have the decoder of `L.interp G`, the masks read by
  `L.mask` and the postconditions read by `L.eval G`. They are at the level `Rank.succ r`
  (`Level.atLevel`) when the program parameters fit at a rank `s` below `Rank.succ r`
  (`ProgramRank` at `s`, and `RankLe s (Rank.succ r)`).
* What is known (`Level.known`) is over the cut at `Rank.succ r` with the empty ambient
  interface; a global knowledge (`Level.Global`) is one that the validity of the claims generates.
  Every global knowledge fits at `Rank.succ r` (`Level.fits_global`, from
  `Claims.AtLevel.fits_global`, `NoStepIndex/ProgramLogic/Combined/Claims.lean`), so at a global
  knowledge the floor of a call leaf disappears (`Level.read_call`): the call leaf reads as the
  claim itself. This is where the two foundations meet in the language.
* A known claim runs (`Level.run`): it gives the weakest precondition at what is known
  (`Level.wp`: over the cut at `Rank.succ r`, at the decoder of what is known, with no
  interface), with the postcondition read at what is known (`Claims.known_pwp`). At the mask,
  the expression and the postcondition of a claim, the weakest precondition at what is known is
  the plain weakest precondition of the claim at what is known (`Level.plain_eq_wp`, by `rfl`;
  `Claims.plain`, `NoStepIndex/ProgramLogic/Knowledge/Positions.lean`), so the rules of the
  positions of a claim apply to the claims of a level as they are.
* A level at a higher rank that reads the names below `Rank.succ r` as the decoder of what is
  known at `L` extends the world of `L`, at every knowledge (`Level.subWorld`, from
  `subWorld_cut_dec`, `NoStepIndex/Model/InvTower/WorldOrder.lean`): the world of a lower level
  is imported as it is (`NoStepIndex/ProgramLogic/Formula/Import.lean`).

| Statement | Here |
|---|---|
| the formulas and the claims | `Form`, `Claim` |
| a level: the meaning of the ghost leaves, of the masks and of the other ranks | `Level` |
| the reading of a formula, which fits at `Rank.succ r` | `Level.eval`, `Level.fits_eval` |
| the decoder of the names, stratified at every knowledge | `Level.interp`, `Level.stratified` |
| the claims of a level, at the level `Rank.succ r` | `Level.claims`, `Level.atLevel` |
| a global knowledge, what is known | `Level.Global`, `Level.known`, `Level.global_known` |
| every global knowledge fits at `Rank.succ r` | `Level.fits_global` |
| at a global knowledge, a call leaf reads as the claim | `Level.read_call` |
| a known claim runs: the weakest precondition at what is known | `Level.wp`, `Level.run` |
| at a claim, it is the plain weakest precondition at what is known | `Level.plain_eq_wp` |
| a level above extends the world of a level below | `Level.subWorld` |

**Universes.** The ranks are in `Type u`, the masks of a level too; the language and the binder
codes are in `Type l`, the codes of the ghost leaves in `Type a`; the base is in
`Type (max v l a)` and the carriers in `Type (max u v l a)`. So the formulas over a carrier are
in the universe of the carrier, as the signature of a world must be, with no lifting: the
universe of every code is bounded by that of the base. `Form` itself takes the universe of each
of its parameters. The universe `v` is found by unification, which compares the arguments of a
maximum in the order of their names: the name of `v` comes after those of `a`, `l` and `u`. At
the HeapLang world all of them are `0`
(`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`). -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l a m x

/-! ## Syntax -/

/-- The formulas over the carrier `X`. `Mask` and `A` are the codes of the masks and of the
ghost leaves, read by a level; `Expr` and `Val` are the expressions and the values of the
language; `Code` are the codes of the binders, decoded at the carrier by `El`. -/
inductive Form (Mask : Type m) (Expr Val : Type l) (A : Type a) (Code : Type l)
    (El : Type x → Code → Type x) (X : Type x) : Type (max m l a x) where
  /-- A proposition of the rank, stored natively: an element of the carrier. -/
  | native (p : X)
  /-- A pure fact. -/
  | fact (p : Prop)
  /-- The separating conjunction. -/
  | sep (p q : Form Mask Expr Val A Code El X)
  /-- The magic wand. -/
  | wand (p q : Form Mask Expr Val A Code El X)
  /-- The disjunction. -/
  | disj (p q : Form Mask Expr Val A Code El X)
  /-- The persistence modality. -/
  | box (p : Form Mask Expr Val A Code El X)
  /-- The universal quantifier over the elements of the code `t`. -/
  | «forall» (t : Code) (p : El X t → Form Mask Expr Val A Code El X)
  /-- The existential quantifier over the elements of the code `t`. -/
  | «exists» (t : Code) (p : El X t → Form Mask Expr Val A Code El X)
  /-- A ghost leaf: the ghost state `a` about the formula `p`, as a name. -/
  | ghost (a : A) (p : Form Mask Expr Val A Code El X)
  /-- A call leaf: the claim about the expression `e` at the mask `E` with the postcondition `Q`,
  read at the knowledge. -/
  | call (E : Mask) (e : Expr) (Q : Val → Form Mask Expr Val A Code El X)

/-- A claim: a mask, an expression and a postcondition formula. -/
structure Claim (Mask : Type m) (Expr Val : Type l) (A : Type a) (Code : Type l)
    (El : Type x → Code → Type x) (X : Type x) : Type (max m l a x) where
  /-- The mask, as a code. -/
  mask : Mask
  /-- The expression. -/
  expr : Expr
  /-- The postcondition. -/
  post : Val → Form Mask Expr Val A Code El X

/-! ## A level -/

section Level
variable {I : Type u} [Rank I]

/-- A level of formulas at the rank `r`: what the ghost leaves and the masks mean, and how the
names of the other ranks are read. A ghost leaf means a proposition that fits at `Rank.succ r`; a
mask means a set of names below `Rank.succ r`; a name of the rank `s ≠ r` means a proposition that
fits at `Rank.succ s`. -/
structure Level (Mask : Type u) (Expr Val : Type l) (A : Type a) (Code : Type l)
    (El : Type (max u v l a) → Code → Type (max u v l a)) (B : Type (max v l a)) [UCMRA B]
    (GF : Type (max u v l a) → Type (max u v l a)) [∀ X, UCMRA (GF X)] (r : I) where
  /-- The meaning of the ghost leaf `a` about the formula `p`. -/
  ghost : A → Form Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF
  /-- A ghost leaf fits at `Rank.succ r`. -/
  fits_ghost : ∀ a p, Fits (Rank.succ r) (ghost a p)
  /-- The meaning of a mask. -/
  mask : Mask → NSet (IName I)
  /-- A mask lies below `Rank.succ r`. -/
  mask_subset : ∀ E, NSet.Subset (mask E) (cut (Rank.succ r))
  /-- The meaning of the names of the other ranks. -/
  rest : (s : I) → Form Mask Expr Val A Code El (Carrier B GF s) → IProp I B GF
  /-- A name of the rank `s` means a proposition that fits at `Rank.succ s`. -/
  fits_rest : ∀ s p, Fits (Rank.succ s) (rest s p)

variable {Mask : Type u} {Expr Val : Type l} {A : Type a} {Code : Type l}
  {El : Type (max u v l a) → Code → Type (max u v l a)}
  {B : Type (max v l a)} [UCMRA B] {GF : Type (max u v l a) → Type (max u v l a)}
  [∀ X, UCMRA (GF X)]
variable {r : I} (L : Level Mask Expr Val A Code El B GF r)

set_option hygiene false in
/-- The formulas of the rank `r`. -/
local notation "Fm" => Form Mask Expr Val A Code El (Carrier B GF r)

set_option hygiene false in
/-- The claims of the rank `r`. -/
local notation "Cl" => Claim Mask Expr Val A Code El (Carrier B GF r)

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF

/-! ### Reading a formula -/

/-- The reading of a formula of the rank `r` at the knowledge `G`: a native leaf is lifted, a
ghost leaf is read by the level, a call leaf is the claim at `G` floored at `Rank.succ r`, and
the connectives are themselves. -/
def Level.eval (G : Know) : Fm → IProp I B GF
  | .native p => lift r p
  | .fact p => iprop(⌜p⌝)
  | .sep p q => iprop(Level.eval G p ∗ Level.eval G q)
  | .wand p q => iprop(Level.eval G p -∗ Level.eval G q)
  | .disj p q => iprop(Level.eval G p ∨ Level.eval G q)
  | .box p => iprop(□ Level.eval G p)
  | .«forall» _ p => iprop(∀ x, Level.eval G (p x))
  | .«exists» _ p => iprop(∃ x, Level.eval G (p x))
  | .ghost a p => L.ghost a p
  | .call E e Q => floor (Rank.succ r) (G ⟨E, e, Q⟩)

/-- **The reading fits at `Rank.succ r`**, at every knowledge: a native leaf fits at `r`, a ghost
leaf by the level, a call leaf by its floor. -/
theorem Level.fits_eval (G : Know) (p : Fm) : Fits (Rank.succ r) (L.eval G p) := by
  induction p with
  | native p => exact (fits_lift r p).mono (Rank.le_succ r)
  | fact p => exact fits_pure _ p
  | sep _ _ ih jh => exact ih.sep jh
  | wand _ _ ih jh => exact ih.wand jh
  | disj _ _ ih jh => exact ih.or jh
  | box _ ih => exact ih.intuitionistically
  | «forall» _ _ ih => exact Fits.forall ih
  | «exists» _ _ ih => exact Fits.exists ih
  | ghost a p _ => exact L.fits_ghost a p
  | call E e Q _ => exact fits_floor

open Classical in
/-- The decoder of the names at the knowledge `G`: a name of the rank `r` is read by `L.eval G`,
a name of another rank by `L.rest`. The test `s = r` is classical. -/
def Level.interp (G : Know) (s : I) (u : Form Mask Expr Val A Code El (Carrier B GF s)) :
    IProp I B GF :=
  if h : s = r then L.eval G (h ▸ u) else L.rest s u

/-- At the rank `r`, the decoder is the reading. -/
theorem Level.interp_self (G : Know) (u : Fm) : L.interp G r u = L.eval G u :=
  dite_eq_left rfl

/-- At another rank, the decoder is `L.rest`. -/
theorem Level.interp_of_ne (G : Know) {s : I} (h : s ≠ r)
    (u : Form Mask Expr Val A Code El (Carrier B GF s)) : L.interp G s u = L.rest s u :=
  dite_eq_right h

/-- **The decoder is stratified at every knowledge.** -/
instance Level.stratified (G : Know) : Stratified (L.interp G) where
  fits s u := by
    by_cases h : s = r
    · subst h; rw [L.interp_self]; exact L.fits_eval G u
    · rw [L.interp_of_ne G h]; exact L.fits_rest s u

/-! ### The claims of a level -/

variable [InvIn GF (Form Mask Expr Val A Code El)]

/-- The domain of a level: the names below `Rank.succ r`. -/
abbrev Level.domain (_ : Level Mask Expr Val A Code El B GF r) : NSet (IName I) :=
  cut (Rank.succ r)

/-- The claims of a level: the decoder at `G` is the decoder of `L.interp G`, a mask is read by
`L.mask`, a postcondition by `L.eval G`. -/
abbrev Level.claims : Claims (IProp I B GF) (IName I) (Label I B GF (Form Mask Expr Val A Code El))
    Expr Val Cl where
  dec G := dec (L.interp G)
  mask c := L.mask c.mask
  expr c := c.expr
  post G c v := L.eval G (c.post v)

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]

/-- A global knowledge of a level: one that the validity of its claims generates, over its domain
and with the empty ambient interface. -/
abbrev Level.Global (G : Know) : Prop := L.claims.Global L.domain ∅ G

/-- What is known at a level. -/
def Level.known : Know := L.claims.known L.domain ∅

/-- What is known is a global knowledge. -/
theorem Level.global_known : L.Global L.known := Claims.global_known

/-- The weakest precondition at what is known: over the domain of the level, at the decoder of
what is known, with no interface, at the mask read from the code `E`. At the mask, the expression
and the postcondition of a claim, read at what is known, it is the plain weakest precondition of
the claim at what is known (`Claims.plain`, `Level.plain_eq_wp`). -/
abbrev Level.wp (E : Mask) (e : Expr) (Q : Val → IProp I B GF) : IProp I B GF :=
  pwp L.domain (L.claims.dec L.known) ∅ ⊥ (L.mask E) e Q

/-- **The plain weakest precondition of a claim at what is known** (`Claims.plain`,
`NoStepIndex/ProgramLogic/Knowledge/Positions.lean`) is the weakest precondition at what is known
of its expression, at its mask, with its postcondition read at what is known. -/
theorem Level.plain_eq_wp (c : Cl) :
    L.claims.plain L.domain L.known c = L.wp c.mask c.expr (fun v => L.eval L.known (c.post v)) :=
  rfl

/-- **A known claim runs**: it gives the weakest precondition at what is known of its expression,
with its postcondition read at what is known, that is its plain weakest precondition at what is
known (`Level.plain_eq_wp`). This is `Claims.known_pwp` at the claims of the level. -/
theorem Level.run (c : Cl) :
    L.known c ⊢ L.wp c.mask c.expr (fun v => L.eval L.known (c.post v)) :=
  Claims.known_pwp (A := L.claims) (S := L.domain) (J := ∅) (c := c)

/-- **The claims are at the level `Rank.succ r`** when the program parameters fit at a rank `s`
below it: world satisfaction fits (`fits_wsat`), the masks lie below `Rank.succ r`, and the
postconditions fit (`Level.fits_eval`). -/
theorem Level.atLevel {s : I} [ProgramRank I B GF State Val s] [hs : RankLe s (Rank.succ r)] :
    L.claims.AtLevel (Rank.succ r) where
  wsat _ _ := fits_wsat
  mask c := L.mask_subset c.mask
  post G _ _ _ := L.fits_eval G _
  state σ := (ProgramRank.fits_stateInterp σ).mono hs.le
  fork v := (ProgramRank.fits_forkPost v).mono hs.le

/-- **Every global knowledge fits at `Rank.succ r`** (`Claims.AtLevel.fits_global`). -/
theorem Level.fits_global {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)]
    {G : Know} (h : L.Global G) : FitsAll (Rank.succ r) G :=
  L.atLevel.fits_global (J := ∅) h

/-- **At a global knowledge, a call leaf reads as the claim**: the floor disappears. -/
theorem Level.read_call {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)]
    {G : Know} (h : L.Global G) (c : Cl) : L.eval G (.call c.mask c.expr c.post) = G c :=
  floor_of_fits (L.fits_global h c)

/-- **A level above extends the world of a level below.** A level `L'` at a higher rank `r'`,
over the same signature, whose names below `Rank.succ r` are read as the decoder of what is known
at `L`, extends the world of what is known at `L` (`SubWorld`), at every knowledge `G` of `L'`:
its domain is larger and its decoder agrees below `Rank.succ r`. -/
theorem Level.subWorld {r' : I} (L' : Level Mask Expr Val A Code El B GF r') (hr : r < r')
    (hrest : ∀ s, s < Rank.succ r → ∀ u, L'.rest s u ⊣⊢ L.interp L.known s u)
    (G : Claim Mask Expr Val A Code El (Carrier B GF r') → IProp I B GF) :
    SubWorld L.domain (L.claims.dec L.known) L'.domain (L'.claims.dec G) := by
  refine subWorld_cut_dec (Rank.succ_le_succ_iff.2 (Rank.le_of_lt hr)) ?_
  intro s hs u
  have hne : s ≠ r' := Rank.ne_of_lt (Rank.lt_of_le_of_lt (Rank.lt_succ_iff.1 hs) hr)
  rw [L'.interp_of_ne G hne]
  exact (hrest s hs u).symm

end Level

end Formula
end NoStepIndex

end

module

public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Model.Formula.Invariants

/-! # Propositions as codes, and the reading of a code

A proposition with a rank in the bound of a level, `.rank (Rank.succ r)`, so at most `r`, is a
code at the level: its native code (`Code.ofProp`, written `↑P`), which a coercion that depends on
the proposition inserts where a code is expected, with the rank found by instance search
(`HasRank P s`, `RankIn s L.bound`: a bound that contains `ω` contains every finite rank). Its
meaning is `P` at every knowledge.

The meaning of a code is a field, `p.pred G`, which the proof mode sees through but does not show
as the proposition a user writes. `Code.Reads p P` computes that proposition, `P` (a function of
the knowledge), by instance search on the syntax of the code: a native code reads as its
proposition, an ask as the knowledge at its claim, a connective and a quantifier as themselves on
the readings of their children, the code of a handle as that handle, and any other code as its
meaning (`Code.Reads.pred`, the default). A library whose node has a meaning to show declares its
reading, one instance proved by `rfl`. A rule whose body is the meaning of a code states it as
`P G` under `[p.Reads P]`, so that the hypotheses and goals it makes show `P`, as the invariants
of a signature do (`HeapLang/Sig/Invariants.lean`).

## Main statements
`Code.ofProp`, `Code.Reads`, `Code.Reads.pred_eq` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v d e

section Propositions
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}

namespace Code

/-! ## A proposition with a rank is a code -/

/-- The native code of a proposition whose rank `s`, found by instance search, is in the bound
of the level, so at most its rank `r`. -/
@[coe] abbrev ofProp (P : IProp I B GF) {s : I} [h : HasRank P s] [hs : RankIn s L.bound] :
    Code L :=
  native P (h.fits.mono (Rank.lt_succ_iff.1 (RankIn.lt (h := hs))))

/-- A proposition with a rank in the bound of a level is a code at the level: `↑P`. -/
instance coeDep_ofProp (P : IProp I B GF) {s : I} [HasRank P s] [RankIn s L.bound] :
    CoeDep (IProp I B GF) P (Code L) :=
  ⟨ofProp P⟩

/-! ## The reading of a code -/

/-- The code `p` reads as `P`: its meaning is `P` at every knowledge, where `P` is the proposition
that instance search computes from the syntax of `p` (an `outParam`). -/
class Reads (p : Code L)
    (P : outParam ((Claim S A (Carrier B GF r) → IProp I B GF) → IProp I B GF)) : Prop where
  /-- The meaning of the code is `P`. -/
  pred_eq : p.pred = P

/-- Every code reads as its meaning: the default, when no other reading is found. -/
instance (priority := low) Reads.pred (p : Code L) : Reads p p.pred :=
  ⟨rfl⟩

/-- A native code reads as its proposition. -/
instance Reads.native (P : IProp I B GF) (h : Fits r P) : Reads (native (L := L) P h) fun _ => P :=
  ⟨rfl⟩

/-- An ask reads as the knowledge at its claim. -/
instance Reads.ofClaim (c : Claim S A (Carrier B GF r)) : Reads (ofClaim (L := L) c) fun G => G c :=
  ⟨rfl⟩

variable {p q : Code L} {P Q : (Claim S A (Carrier B GF r) → IProp I B GF) → IProp I B GF}

/-- The code of the handle of the invariant of `p` in `N` reads as that handle. -/
instance Reads.inv [InvIn GF (Form S A)] [FragmentIn handles.{max u v} S] [Handles L]
    (N : NSet Name) : Reads (p.inv N) fun _ => p.handle N :=
  ⟨rfl⟩

section Connectives
variable {TyCode : Type (max u v)} {El : Type (max u v) → TyCode → Type (max u v)}
  [Connectives L El]

/-- A pure proposition reads as itself. -/
instance Reads.pure (φ : Prop) : Reads (Code.pure (L := L) φ) fun _ => iprop(⌜φ⌝) :=
  ⟨rfl⟩

/-- The separating conjunction reads as that of the readings. -/
instance Reads.sep [hp : Reads p P] [hq : Reads q Q] : Reads (p.sep q) fun G => iprop(P G ∗ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

/-- The magic wand reads as that of the readings. -/
instance Reads.wand [hp : Reads p P] [hq : Reads q Q] :
    Reads (p.wand q) fun G => iprop(P G -∗ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

/-- The disjunction reads as that of the readings. -/
instance Reads.or [hp : Reads p P] [hq : Reads q Q] : Reads (p.or q) fun G => iprop(P G ∨ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

/-- The intuitionistic modality reads as that of the reading. -/
instance Reads.box [hp : Reads p P] : Reads p.box fun G => iprop(□ P G) :=
  ⟨by rw [← hp.pred_eq]⟩

variable {t : TyCode} {p' : El (Carrier B GF r) t → Code L}
  {P' : El (Carrier B GF r) t → (Claim S A (Carrier B GF r) → IProp I B GF) → IProp I B GF}

/-- The universal quantifier over a type code reads as that of the readings. -/
instance Reads.forall [hp : ∀ x, Reads (p' x) (P' x)] :
    Reads (Code.forall t p') fun G => iprop(∀ x, P' x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

/-- The existential quantifier over a type code reads as that of the readings. -/
instance Reads.exists [hp : ∀ x, Reads (p' x) (P' x)] :
    Reads (Code.exists t p') fun G => iprop(∃ x, P' x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

/-- The finite separating conjunction reads as that of the readings. -/
instance Reads.bigSepL {α : Type _} {p : α → Code L}
    {P : α → (Claim S A (Carrier B GF r) → IProp I B GF) → IProp I B GF}
    [hp : ∀ x, Reads (p x) (P x)] (xs : List α) :
    Reads (bigSepL p xs) fun G => iprop([∗list] x ∈ xs, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

end Connectives

end Code

end Propositions

section Data
variable {I : Type (max d e + 1)} [Rank I] {S A : Signature.{max d e + 1}} {B : Type (max d e)}
  [UCMRA B] {GF : Type (max d e + 1) → Type (max d e + 1)} [∀ X, UCMRA (GF X)] {r : I}
  {Ops : TyOps.{max d e}} {L : Level.{max d e + 1, max d e} S A B GF r}
  [Connectives L (Ty.El (Ops := Ops))] {α : Type e} {p : α → Code L}
  {P : α → (Claim S A (Carrier B GF r) → IProp I B GF) → IProp I B GF}

namespace Code

/-- The existential quantifier over a type of data reads as that of the readings. -/
instance Reads.existsData [hp : ∀ x, Reads (p x) (P x)] :
    Reads (existsData p) fun G => iprop(∃ x, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

/-- The universal quantifier over a type of data reads as that of the readings. -/
instance Reads.forallData [hp : ∀ x, Reads (p x) (P x)] :
    Reads (forallData p) fun G => iprop(∀ x, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

end Code

end Data

end Formula
end NoStepIndex

end

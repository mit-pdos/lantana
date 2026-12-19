module

public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Model.Formula.Invariants

/-! # Propositions as codes, and what a code means

A proposition whose rank is in the bound of a level is a code at the level, its native code `↑P`
(`Code.ofProp`). The meaning of a code is a field, which the proof mode does not show as the
proposition a user wrote; `Code.Means p P` computes that proposition from the syntax of the code,
by instance search. A rule whose body is the meaning of a code states it as `P G` under
`[p.Means P]`, so that the goals it makes show `P`. A proposition whose rank is not in the bound,
such as a library's handle, is a code when it has one (`HasCode L P`). -/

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

/-- The native code of a proposition whose rank, found by instance search, is in the bound. -/
@[coe] abbrev ofProp (P : IProp I B GF) {s : I} [h : HasRank P s] [hs : RankIn s L.bound] :
    Code L :=
  native P (h.fits.mono (Rank.lt_succ_iff.1 (RankIn.lt (h := hs))))

instance coeDep_ofProp (P : IProp I B GF) {s : I} [HasRank P s] [RankIn s L.bound] :
    CoeDep (IProp I B GF) P (Code L) :=
  ⟨ofProp P⟩

/-! ## What a code means -/

/-- The code `p` means `P`: its meaning is `P` at every knowledge, where `P` is the proposition
that instance search computes from the syntax of `p` (an `outParam`), as the user wrote it. -/
class Means (p : Code L) (P : outParam L.PredK) : Prop where
  /-- The meaning of the code is `P`. -/
  pred_eq : p.pred = P

/-- The default, when no other instance applies. -/
instance (priority := low) Means.pred (p : Code L) : Means p p.pred :=
  ⟨rfl⟩

instance Means.native (P : IProp I B GF) (h : Fits r P) : Means (native (L := L) P h) fun _ => P :=
  ⟨rfl⟩

/-- Under a reducible definition, as `abbrev c : Code L := ↑P`, `Means.native` would leave its
proof argument unassigned, and instance search skips an answer with a metavariable. -/
instance Means.ofProp (P : IProp I B GF) {s : I} [HasRank P s] [RankIn s L.bound] :
    Means (ofProp (L := L) P) fun _ => P :=
  ⟨rfl⟩

instance Means.ofClaim (c : L.Claim) : Means (ofClaim c) fun G => G c :=
  ⟨rfl⟩

variable {p q : Code L} {P Q : L.PredK}

instance Means.inv [InvIn GF (Form S A)] [FragmentIn handles.{max u v} S] [Handles L]
    (N : NSet Name) : Means (p.inv N) fun _ => p.handle N :=
  ⟨rfl⟩

instance Means.ite {c : Prop} [Decidable c] [hp : Means p P] [hq : Means q Q] :
    Means (if c then p else q) fun G => if c then P G else Q G :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]; split <;> rfl⟩

instance Means.dite {c : Prop} [Decidable c] {p : c → Code L} {q : ¬c → Code L}
    {P : c → L.PredK} {Q : ¬c → L.PredK} [hp : ∀ h, Means (p h) (P h)]
    [hq : ∀ h, Means (q h) (Q h)] :
    Means (if h : c then p h else q h) fun G => if h : c then P h G else Q h G :=
  ⟨by split <;> simp only [(hp _).pred_eq, (hq _).pred_eq, *]⟩

section Connectives
variable {TyCode : Type (max u v)} {El : Type (max u v) → TyCode → Type (max u v)}
  [Connectives L El]

instance Means.pure (φ : Prop) : Means (Code.pure (L := L) φ) fun _ => iprop(⌜φ⌝) :=
  ⟨rfl⟩

instance Means.sep [hp : Means p P] [hq : Means q Q] : Means (p.sep q) fun G => iprop(P G ∗ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

instance Means.wand [hp : Means p P] [hq : Means q Q] :
    Means (p.wand q) fun G => iprop(P G -∗ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

instance Means.or [hp : Means p P] [hq : Means q Q] : Means (p.or q) fun G => iprop(P G ∨ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

instance Means.box [hp : Means p P] : Means p.box fun G => iprop(□ P G) :=
  ⟨by rw [← hp.pred_eq]⟩

variable {t : TyCode} {p' : El (Carrier B GF r) t → Code L} {P' : El (Carrier B GF r) t → L.PredK}

instance Means.forall [hp : ∀ x, Means (p' x) (P' x)] :
    Means (Code.forall t p') fun G => iprop(∀ x, P' x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

instance Means.exists [hp : ∀ x, Means (p' x) (P' x)] :
    Means (Code.exists t p') fun G => iprop(∃ x, P' x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

instance Means.bigSepL {α : Type _} {p : α → Code L} {P : α → L.PredK}
    [hp : ∀ x, Means (p x) (P x)] (xs : List α) :
    Means (bigSepL p xs) fun G => iprop([∗list] x ∈ xs, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

end Connectives

end Code

end Propositions

section Data
variable {I : Type (max d e + 1)} [Rank I] {S A : Signature.{max d e + 1}} {B : Type (max d e)}
  [UCMRA B] {GF : Type (max d e + 1) → Type (max d e + 1)} [∀ X, UCMRA (GF X)] {r : I}
  {Ops : TyOps.{max d e}} {L : Level.{max d e + 1, max d e} S A B GF r}
  [Connectives L (Ty.El (Ops := Ops))] {α : Type e} {p : α → Code L} {P : α → L.PredK}

namespace Code

instance Means.existsData [hp : ∀ x, Means (p x) (P x)] :
    Means (existsData p) fun G => iprop(∃ x, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

instance Means.forallData [hp : ∀ x, Means (p x) (P x)] :
    Means (forallData p) fun G => iprop(∀ x, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

end Code

end Data

/-! ## A proposition with a code

A proposition whose rank is not in the bound has no native code; it is a code when a code means it
at every knowledge (`HasCode`), the class in the direction opposite to `Code.Means`. -/

section Handles
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

/-- The proposition `P` has a code at the level `L`, one that means `P` at every knowledge. A
library declares one instance per handle, by unfolding the handle and `infer_instance`. -/
class HasCode (L : Level S A B GF r) (P : IProp I B GF) where
  /-- The code. -/
  code : Code L
  /-- The code means `P` at every knowledge. -/
  pred_eq : code.pred = fun _ => P

namespace Code
variable {L : Level S A B GF r}

/-- The code of a proposition with a code, under the proposition's name: the formula of the
declared code, and the meaning `P`. Written `↑P`, and `P` inside `code(…)`. -/
@[coe] def ofHasCode (P : IProp I B GF) [h : HasCode L P] : Code L :=
  h.code.stated (fun _ => P) h.pred_eq

instance Means.ofHasCode (P : IProp I B GF) [HasCode L P] :
    Means (ofHasCode (L := L) P) fun _ => P :=
  ⟨rfl⟩

/-- Low priority: a proposition with a rank in the bound is its native code first. -/
instance (priority := low) coeDep_ofHasCode (P : IProp I B GF) [HasCode L P] :
    CoeDep (IProp I B GF) P (Code L) :=
  ⟨ofHasCode P⟩

end Code

namespace HasCode
variable {L : Level S A B GF r} {P Q : IProp I B GF}

instance (priority := low) ofRank (P : IProp I B GF) {s : I} [HasRank P s] [RankIn s L.bound] :
    HasCode L P :=
  ⟨Code.ofProp P, rfl⟩

noncomputable instance handle [InvIn GF (Form S A)] [FragmentIn handles.{max u v} S] [Handles L]
    (p : Code L) (N : NSet Name) : HasCode L (p.handle N) :=
  ⟨p.inv N, rfl⟩

section Connectives
variable {TyCode : Type (max u v)} {El : Type (max u v) → TyCode → Type (max u v)}
  [Connectives L El]

instance pure (φ : Prop) : HasCode L iprop(⌜φ⌝) :=
  ⟨Code.pure φ, rfl⟩

instance sep [HasCode L P] [HasCode L Q] : HasCode L iprop(P ∗ Q) :=
  ⟨(Code.ofHasCode P).sep (Code.ofHasCode Q), rfl⟩

/-- A conjunction with a persistent side is the separating conjunction of its sides. -/
instance and [HasCode L P] [HasCode L Q] [Std.TCOr (Persistent P) (Persistent Q)] :
    HasCode L iprop(P ∧ Q) :=
  ⟨(Code.ofHasCode P).sep (Code.ofHasCode Q),
    funext fun _ => BI.equiv_iff.2 (persistent_and_sep (P := P) (Q := Q)).symm⟩

instance or [HasCode L P] [HasCode L Q] : HasCode L iprop(P ∨ Q) :=
  ⟨(Code.ofHasCode P).or (Code.ofHasCode Q), rfl⟩

instance wand [HasCode L P] [HasCode L Q] : HasCode L iprop(P -∗ Q) :=
  ⟨(Code.ofHasCode P).wand (Code.ofHasCode Q), rfl⟩

instance box [HasCode L P] : HasCode L iprop(□ P) :=
  ⟨(Code.ofHasCode P).box, rfl⟩

noncomputable instance bigSepL {α : Type _} {P : α → IProp I B GF} [∀ x, HasCode L (P x)]
    (xs : List α) : HasCode L iprop([∗list] x ∈ xs, P x) :=
  ⟨Code.bigSepL (fun x => Code.ofHasCode (P x)) xs, rfl⟩

end Connectives

end HasCode

end Handles

section HandlesData
variable {I : Type (max d e + 1)} [Rank I] {S A : Signature.{max d e + 1}} {B : Type (max d e)}
  [UCMRA B] {GF : Type (max d e + 1) → Type (max d e + 1)} [∀ X, UCMRA (GF X)] {r : I}
  {Ops : TyOps.{max d e}} {L : Level.{max d e + 1, max d e} S A B GF r}
  [Connectives L (Ty.El (Ops := Ops))] {α : Type e} {P : α → IProp I B GF}

instance HasCode.«exists» [∀ x, HasCode L (P x)] : HasCode L iprop(∃ x, P x) :=
  ⟨Code.existsData fun x => Code.ofHasCode (P x), rfl⟩

instance HasCode.«forall» [∀ x, HasCode L (P x)] : HasCode L iprop(∀ x, P x) :=
  ⟨Code.forallData fun x => Code.ofHasCode (P x), rfl⟩

end HandlesData

end Formula
end NoStepIndex

end

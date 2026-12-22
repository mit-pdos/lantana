import CallStudy.Exact

/-! A sufficient obstruction to exact unfolding, with an arbitrary spatial
frame and just one visible label. The frame can be exclusive. -/

noncomputable section
namespace NoStepIndex.CallStudy.Exposure
open Iris BI Iris.ProofMode Iris.Std.LawfulSet Iris.ProgramLogic
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] {r : Ordinal.{0}}
  {β : Bound Ordinal.{0}} [RankIn r β]
  {D : (s : Ordinal.{0}) → LabelAt B GF U s → iProp B GF}
  {R X Q : iProp B GF}

/-- An invariant that lends X while retaining its own body gives any
update-closed consequence of X. -/
theorem borrow (x : LabelAt B GF U r) (lend : D r x ⊢ D r x ∗ X)
    (use : X ⊢ Q) (absorb : fupd β (dec D) ⊤ ⊤ Q ⊢ Q) :
    invAt ⊤ r x ⊢ Q := by
  iintro #I
  iapply absorb
  imod invAt_acc (D := D) x subset_refl $$ I with ⟨H, Hclose⟩
  icases lend $$ H with ⟨H, HX⟩
  imod Hclose $$ H
  imodintro
  iapply use $$ HX

/-- If a proof of Q allows one to install the invariant, its frame alone
already suffices. The circularity uses the self-allocation rule. -/
theorem force (x : LabelAt B GF U r) (lend : D r x ⊢ D r x ∗ X)
    (use : X ⊢ Q) (absorb : fupd β (dec D) ⊤ ⊤ Q ⊢ Q)
    (install : R ∗ □ Q ⊢ D r x) : R ⊢ Q := by
  have can := borrow x lend use absorb
  iintro HR
  iapply absorb
  imod invAt_alloc_self (D := D) x ⊤ $$ [HR] with #I
  · iintro #I
    iapply install
    isplitl [HR]
    · iexact HR
    · imodintro
      iapply can $$ I
  imodintro
  iapply can $$ I

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  {J : CallSpec B GF Expr Val} {e : Expr} {Φ : Val → iProp B GF} {P : iProp B GF}

theorem triple_closed :
    fupd β (dec D) ⊤ ⊤ iprop(P -∗ pwp β (dec D) J ⊥ ⊤ e Φ) ⊢
      P -∗ pwp β (dec D) J ⊥ ⊤ e Φ := by
  iintro H HP
  imod H
  iapply H $$ HP

/-- Even with a required linear footprint, exactness at a full-mask
triple would let that footprint run the code without any ticket. -/
theorem framed (x : LabelAt B GF U r)
    (body : D r x = iprop(R ∗ □ X))
    (eq : X = iprop(P -∗ pwp β (dec D) J ⊥ ⊤ e Φ)) :
    R ⊢ P -∗ pwp β (dec D) J ⊥ ⊤ e Φ := by
  subst X
  refine force (X := iprop(P -∗ pwp β (dec D) J ⊥ ⊤ e Φ)) x ?_ .rfl triple_closed ?_
  · rw [body]
    iintro ⟨HR, #H⟩
    isplitl [HR]
    · iframe HR H
    · iexact H
  · rw [body]


section Single

variable {R : iProp B GF}
  (encode : iProp B GF → (s : Ordinal.{0}) → LabelAt B GF U s → iProp B GF)
  (Q : (Label Ordinal.{0} B GF U → iProp B GF) → iProp B GF)

omit [RankIn r β] [InvIn GF U] in
theorem installable {X : iProp B GF}
    (e : X = Q (dec (encode R))) (install : R ⊢ R ∗ □ X) :
    X = Q (dec (encode iprop(R ∗ □ X))) := by
  have same : iprop(R ∗ □ X) = R := Std.le_antisymm sep_elim_left install
  rw [same]
  exact e

/-- Exact characterization of the single-body equation for a persistent frame.
The observation of this frame may include arbitrary other labels. -/
theorem classify [Persistent R] (x : LabelAt B GF U r)
    (reads : ∀ P, encode P r x = P)
    (closed : ∀ d, fupd β d ⊤ ⊤ (Q d) ⊢ Q d) (X : iProp B GF) :
    X = Q (dec (encode iprop(R ∗ □ X))) ↔
      X = Q (dec (encode R)) ∧ (R ⊢ X) := by
  have dup {Z : iProp B GF} (h : R ⊢ Z) : R ⊢ R ∗ □ Z := by
    iintro #H
    isplit
    · iexact H
    · imodintro
      iapply h $$ H
  constructor
  · intro e
    let E := encode iprop(R ∗ □ X)
    have obtainX : R ⊢ X := by
      refine force (β := β) (D := E) (X := X) x ?_ .rfl ?_ ?_
      · unfold E
        rw [reads]
        iintro ⟨H, #HZ⟩
        isplitl [H]
        · iframe H HZ
        · iexact HZ
      · exact (fupd_mono (Std.le_of_eq e)).trans
          ((closed _).trans (Std.le_of_eq e.symm))
      · unfold E
        rw [reads]
    have same : iprop(R ∗ □ X) = R := Std.le_antisymm sep_elim_left (dup obtainX)
    rw [same] at e
    exact ⟨e, obtainX⟩
  · rintro ⟨e, h⟩
    exact installable encode Q e (dup h)

end Single

end NoStepIndex.CallStudy.Exposure

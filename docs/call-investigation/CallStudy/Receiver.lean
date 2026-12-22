import CallStudy.Sites

/-! At a live transfer the caller may only need to satisfy one receiver.
Quantifying over different classes of receivers gives different exact tests. -/

noncomputable section
namespace NoStepIndex.CallStudy.Receiver
open Iris BI Iris.ProofMode Iris.ProgramLogic
open Ordinals (Ordinal)
open Switch

section Logic

variable {PROP : Type _} [BI PROP] {A B Q : PROP}

/-- A is delivered to an arbitrary continuation expecting B and returning Q. -/
def Pass (A B Q : PROP) := ((B -∗ Q) ∗ A ⊢ Q)

theorem pass_iff : Pass A B Q ↔ A ⊢ (B -∗ Q) -∗ Q :=
  ⟨wand_intro_left, fun h => sep_comm.1.trans (wand_elim h)⟩

theorem all_iff : (∀ Q, Pass A B Q) ↔ A ⊢ B := by
  constructor
  · intro use
    exact emp_sep.2.trans ((sep_mono_left wand_rfl).trans (use B))
  · exact fun h _ => (sep_mono_right h).trans wand_elim_left

end Logic

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {E : NSet Name} {A R Q : iProp B GF}

theorem via_update (h : A ⊢ fupd β d E E R) (close : fupd β d E E Q ⊢ Q) :
    Pass A R Q :=
  (sep_mono_right h).trans <| fupd_frame_left.trans <|
    (fupd_mono wand_elim_left).trans close

/-- A later demand for an extra resource, such as genCert, preserves closure. -/
theorem under_wand (close : fupd β d E E Q ⊢ Q) :
    fupd β d E E iprop(A -∗ Q) ⊢ A -∗ Q :=
  wand_intro (fupd_frame_right.trans ((fupd_mono wand_elim_left).trans close))

/-- Necessity uses the update of R itself as the answer. -/
theorem closed_iff :
    (∀ Q, (fupd β d E E Q ⊢ Q) → Pass A R Q) ↔ A ⊢ fupd β d E E R := by
  constructor
  · intro use
    exact emp_sep.2.trans <| (sep_mono_left (wand_intro (emp_sep.1.trans fupd_intro))).trans
      (use _ fupd_trans)
  · exact fun h _ => via_update h

variable {I M H : Type _} (S : Convention B GF I M H)
  {Expr State Obs : Type _} [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  (γ : Bound Ordinal.{0})
  (decode : (I × M × H → iProp B GF) → Label Ordinal.{0} B GF U → iProp B GF)
  (e : H → Expr) {i j : I} {m n : M} {a : H}

abbrev K := certified S decode e γ
abbrev N := (chain S decode e).plain γ ∅ (K S γ decode e)
abbrev answer (a : H) :=
  pwp γ (decode (K S γ decode e)) ∅ ⊥ ⊤ (e a) (fun w => nomatch w)

/-- The receiver may use the restored context and the caller's complete
package. The desired answer is one final WP. -/
theorem receive {P : iProp B GF} (ok : S.admissible i m a)
    (test : Pass P (input S (record S (K S γ decode e)) (i, m, a)) (answer S γ decode e a)) :
    ticket S (K S γ decode e) i m ∗ P ⊢ answer S γ decode e a := by
  iintro ⟨Hk, Hp⟩
  ihave H := Hk $$ %a %ok
  iapply (show _ ∗ P ⊢ _ from test)
  isplitl [H]
  · iapply Claims.known_plain (A := chain S decode e) (c := (i, m, a)) $$ H
  · iexact Hp

abbrev live (i : I) (m : M) (a : H) (j : I) (n : M) :=
  iprop(S.restored i m a ∗ S.cells i m ∗
    (S.park i j ∗ S.cells j n ∗ S.stack j n ∗ ticket S (N S γ decode e) j n) ∗
    S.payload i a j true)

/-- Accept the sender's original opaque continuation if the live offer can
be installed under a final-world update. No other slot or decoder changes. -/
theorem cross (ok : S.admissible i m a) (good : S.good j n)
    (put : Sites.crossing S (N S γ decode e) i a j ⊢
      fupd γ (decode (K S γ decode e)) ⊤ ⊤ (Sites.crossing S (K S γ decode e) i a j)) :
    ticket S (K S γ decode e) i m ∗ live S γ decode e i m a j n ⊢
      answer S γ decode e a := by
  refine receive S γ decode e ok (via_update ?_ fupd_gwp)
  iintro ⟨Hr, Hc, Ho, Hp⟩
  have first := park_caller S S (G := N S γ decode e) (i := i) good
  ihave H := first $$ Ho
  imod put $$ [H Hp] with Hcross
  · isplitl [H]
    · iexact H
    · iexact Hp
  imodintro
  isplitl [Hr]
  · iexact Hr
  isplitl [Hc]
  · iexact Hc
  iexists j, true
  iexact Hcross

end NoStepIndex.CallStudy.Receiver

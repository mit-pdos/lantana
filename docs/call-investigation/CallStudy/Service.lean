import CallStudy.Handoff

/-! Return an immediately usable service from a guarded family of programs.
The service can include the ghost operation that creates the next child. -/
noncomputable section
namespace NoStepIndex.CallStudy.Service
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)
open Switch Handoff

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] {C D : Type _}
  {Expr State Obs : Type _} (β : Bound Ordinal.{0})

section Abstract

variable {Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  (A : Claims B GF U Expr Val C)

/-- Service is an arbitrary theorem about a proposed interpretation.
Its proof may assume issuance, but cannot call itself. Each producer's
proof can use the resulting theorem, even before its physical guard. -/
theorem link (out : D → C) (env : Frame.Table B GF C → Frame.Table B GF D)
    (mono : Lattice.Monotone env) (service : Frame.Table B GF C → Prop)
    (provide : ∀ X, Retain.stage (A.valid β ∅) X →
      (∀ a, env X a ⊢ X (out a)) → service X)
    (verify : ∀ X, Retain.stage (A.valid β ∅) X → service X →
      ∀ a, env X a ∗ A.pre X (out a) ⊢
        initialWP A β X (A.mask (out a)) (A.expr (out a)) (A.post X (out a))) :
    ∀ X, Retain.stage (A.valid β ∅) X → service X :=
  fun X hx => provide X hx (Frame.group A β out env mono
    (fun Y hy issue => verify Y hy (provide Y hy issue)) hx)

end Abstract

section Child

variable [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  {I M H : Type _} (S : Convention B GF I M H)
  (dec : Table S → Label Ordinal.{0} B GF U → iProp B GF) (loop : H → Expr)
  {W : Type _} (idx : W → I) (img : W → M)
  (raw owned : Table S → W → iProp B GF)

/-- The caller gets its authority back alongside a parked child. -/
def spawn (X : Table S) :=
  ∀ w, raw X w ⊢ |==> (owned X w ∗ record S X (idx w))

/-- The preparation may allocate ghost state, move resources between
contexts and return any frame. Only the captured part needs positivity.
The run proof can assume the same child creation service for all children. -/
theorem children (good : ∀ w, S.good (idx w) (img w))
    (capture : Table S → W → iProp B GF) (mono : Lattice.Monotone capture)
    (prepare : ∀ X, Stage S dec loop β X → ∀ w,
      raw X w ⊢ |==> (owned X w ∗ S.cells (idx w) (img w) ∗
        S.stack (idx w) (img w) ∗ capture X w))
    (run : ∀ X, Stage S dec loop β X → spawn S idx raw owned X →
      ∀ w a, S.admissible (idx w) (img w) a →
        capture X w ∗ input S (record S X) (idx w, img w, a) ⊢
          initialWP (chain S dec loop) β X ⊤ (loop a) (fun v => nomatch v)) :
    ∀ X, Stage S dec loop β X → spawn S idx raw owned X := by
  let R := {p : W × H // S.admissible (idx p.1) (img p.1) p.2}
  let out := fun p : R => (idx p.val.1, img p.val.1, p.val.2)
  let env := fun X (p : R) => capture X p.val.1
  refine link β (chain S dec loop) out env (fun _ _ h _ => mono h _)
    (spawn S idx raw owned) ?_ ?_
  · intro X hx issue w
    have give : capture X w ⊢ ticket S X (idx w) (img w) := by
      iintro Hc %a %ok
      iapply issue ⟨(w, a), ok⟩ $$ Hc
    exact (prepare X hx w).trans (bupd_mono (sep_mono_right
      ((sep_mono_right (sep_mono_right give)).trans (pack S (good w)))))
  · exact fun X hx mk p => run X hx mk p.val.1 p.val.2 p.property

end Child
end NoStepIndex.CallStudy.Service

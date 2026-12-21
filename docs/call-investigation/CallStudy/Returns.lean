import CallStudy.Direct

/-! When the short proof rule suffices even for the canonical choice of knowledge. -/

noncomputable section
namespace NoStepIndex.CallStudy
open Iris BI Iris.Std.LawfulSet Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {C : Type _} {A : Claims B GF U Expr Val C} {G : C → iProp B GF} {c : C}
  {J : CallSpec B GF Expr Val}

/-- One abstract operation returns a value to its context. This relation concerns
only adjacent abstract calls, never physical steps. -/
def Returns (A : Claims B GF U Expr Val C) (next now : Expr) : Prop :=
  ∃ (c : C) (K : Expr → Expr) (w : Val), Context K ∧ toVal (A.expr c) = none ∧
    now = K (A.expr c) ∧ next = K (ofVal w)

/-- Coinduct across program steps. Induct across consecutive abstract calls. -/
theorem body_direct (wf : WellFounded (Returns A)) :
    pwpConf β (A.dec G) (A.relative ∅ G) ⊥ ≤
      gwpConf β (A.dec G) ∅ (obligations A G) (obligations A G) := by
  let H := obligations A G
  let W := pwpConf β (A.dec G) (A.relative ∅ G) ⊥
  refine Lattice.gpaco_cofix wpStep_monotone wpClo_monotone fun g' hh hw => ?_
  have proof (e : Expr) (E : NSet Name) (Q : Val → iProp B GF) :
      W (E, e, Q) ⊢ gwp β (A.dec G) ∅ H g' E e Q := by
    induction e using wf.induction generalizing E Q with
    | h e ih =>
      refine pwp_unfold.1.trans <| (fupd_mono (or_elim ?_ ?_)).trans fupd_gwp
      · exact (wpPre_monotone (fun a => (hw a).trans gwp_base) _).trans wpPre_gwp
      · refine (CallSpec.call_union _).1.trans <| or_elim ?_
          ((CallSpec.call_empty _).trans false_elim)
        rw [← runs_eq]
        simp only [runs]
        iintro ⟨%c, %K, %h, HG, HP, HK⟩
        obtain ⟨hK, rfl, hm, hn⟩ := h
        iapply gwp_bind_wand K (Ψ := A.post G c)
        isplitl [HG HP]
        · iapply gwp_mask_mono hm
          iapply gwp_hyp_mono (g := obligations A G) (fun _ => .rfl) hh
          iapply run A hn
          iframe HG HP
        · iintro %w Hw
          iapply ih _ ⟨c, K, w, hK, hn, rfl, rfl⟩ E Q
          iapply HK $$ Hw
  exact fun ⟨E, e, Q⟩ => proof e E Q

theorem direct_eq_valid (wf : WellFounded (Returns A)) :
    direct A β = valid A β := by
  funext G c
  unfold direct valid
  rw [physical_eq, body_eq, Std.le_antisymm direct_body_le (body_direct wf)]

theorem direct_eq_known (wf : WellFounded (Returns A)) :
    Lattice.known (direct A β) = known A β := by
  rw [direct_eq_valid wf]
  rfl

end NoStepIndex.CallStudy

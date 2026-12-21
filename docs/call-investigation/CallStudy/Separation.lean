import CallStudy.Comparison
import CallStudy.Returns
import NoStepIndex.Model.Inv.Soundness

/-! The cheaper validity can change *canonical knowledge*. A four-expression language
satisfies the existing abstract Language / Context interface. A stuck call can return
straight back to the same stuck call. -/

noncomputable section
namespace NoStepIndex.CallStudy.Separation
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals (Ordinal)

inductive Exp where
  | val | stuck | tick | ret
open Exp

inductive Step : Exp × Unit → List Unit → Exp × Unit × List Exp → Prop where
  | tick : Step (.tick, ()) [] (.stuck, (), [])
  | ret : Step (.ret, ()) [] (.val, (), [])

instance : Language Exp Unit Unit Unit where
  primStep := Step
  toVal e := match e with | .val => some () | _ => none
  ofVal _ := val
  coe_of_toVal_eq_some := by rintro e ⟨⟩ h; cases e <;> first | rfl | contradiction
  toVal_coe _ := rfl
  val_stuck h := by cases h <;> rfl

def loop : Exp → Exp
  | .val | .stuck => stuck
  | .tick | .ret => tick

instance : Context loop where
  toVal_eq_none_fill := by intro e _; cases e <;> rfl
  primStep_fill h := by cases h <;> exact Step.tick
  primStep_fill_inv := by
    intro e σ obs e' σ' ts hn h
    change Step _ _ _ at h
    cases e with
    | val => contradiction
    | stuck => cases h
    | tick => cases h; exact ⟨stuck, rfl, Step.tick⟩
    | ret => cases h; exact ⟨val, rfl, Step.ret⟩

theorem tick_step : tick -ᵖ-> stuck where
  safe _ := ⟨_, _, _, Step.tick⟩
  deterministic h := by cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Both val and stuck have no physical successor. -/
def Ended (e : Exp) : Prop := e = val ∨ e = stuck

theorem input_ended {K : Exp → Exp} [Context K] {e : Exp} (h : Ended (K e)) : Ended e := by
  have stop {x : Exp} (s : (e, ()) -<[]>-> (x, (), [])) : False := by
    have k : Step (K e, ()) [] (K x, (), []) := Context.primStep_fill (K := K) s
    rcases h with he | he <;> rw [he] at k <;> cases k
  cases e with
  | val => exact .inl rfl
  | stuck => exact .inr rfl
  | tick => exact (stop Step.tick).elim
  | ret => exact (stop Step.ret).elim

/-- ret steps to the unique value. Its image forces K val to be a step target. -/
theorem return_ended (K : Exp → Exp) [Context K] : Ended (K val) := by
  have k : Step (K ret, ()) [] (K val, (), []) :=
    Context.primStep_fill (K := K) (e := ret) (e' := val) Step.ret
  generalize K val = y at k ⊢
  generalize K ret = z at k
  cases k
  · exact .inr rfl
  · exact .inl rfl

variable {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] {β : Bound Ordinal.{0}}
  {d : Label Ordinal.{0} Unit GF U → iProp Unit GF}

local instance : ProgramG Unit GF Unit Unit where
  stateInterp _ := iprop(True)
  forkPost _ := iprop(True)

inductive Job where
  | op | client
open Job

/-- The client steps to stuck. It is required to establish False if the token of
the other claim is persistently available. The other claim promises True. -/
def claims (d : Label Ordinal.{0} Unit GF U → iProp Unit GF) :
    Claims Unit GF U Exp Unit Job where
  dec _ := d
  expr | op => stuck | client => tick
  mask _ := ⊤
  pre G | op => iprop(True) | client => iprop(□ G op)
  post _ c _ := iprop(⌜c = op⌝)

omit [InvIn GF U] in
theorem returns_loop : Returns (claims d) stuck stuck :=
  ⟨op, loop, (), inferInstance, rfl, rfl, rfl⟩


/-- The open body can spend a token on every visit. -/
theorem repeated {G : Job → iProp Unit GF} :
    □ G op ⊢ assumeWP β d (runs (claims d) G)
      (⊤, stuck, (claims d).post G client) := by
  let a : Conf Unit GF Exp Unit := (⊤, stuck, (claims d).post G client)
  let X : Conf Unit GF Exp Unit → iProp Unit GF := fun x => iprop(⌜x = a⌝ ∗ □ G op)
  have hx : X ≤ assumeWP β d (runs (claims d) G) := by
    apply Lattice.gfp_coind
    refine Std.le_trans ?_ Lattice.gpaco_base
    intro x
    iintro ⟨%he, #H⟩
    subst x
    simp only [a, runs]
    iexists op, loop
    isplit
    · ipureintro
      exact ⟨inferInstance, rfl, subset_refl, rfl⟩
    iframe H
    isplitr
    · exact true_intro
    · iintro %w -
      isplitr
      · ipureintro
        rfl
      · iexact H
  exact (emp_sep.2.trans (sep_mono_left (pure_intro rfl))).trans (hx a)

/-- The original canonical knowledge admits the conditional client. -/
theorem original_client : ⊢ (claims d).known β ∅ client := by
  rw [← known_eq]
  refine Lattice.known_intro fun G _ => ?_
  unfold valid
  refine wand_intro (sep_elim_right.trans ?_)
  exact repeated.trans (wpPre_pure_step tick_step)

/-- An upper bound on physical WP with the bare obligations. At a terminal expression,
even stuck, we can demand the postcondition of the unique possible value. -/
def test (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} Unit GF U → iProp Unit GF) :
    Conf Unit GF Exp Unit → iProp Unit GF
  | (E, e, Q) => iprop(⌜Ended e⌝ -∗ fupd β d E E (Q ()))

theorem closed : wpClo β d (test β d) ≤ test β d := by
  rintro ⟨E, e, Q⟩
  simp only [wpClo, bindClo, weakenClo, fupdClo, test]
  iintro (⟨%K, %e', %P, %h, H, HK⟩ | ⟨%E', %P, %hm, H, HK⟩ | H) %he
  · obtain ⟨hK, rfl⟩ := h
    imod H $$ %(input_ended he) with HP
    iapply HK $$ HP %(return_ended K)
  · iapply fupd_mask_mono hm
    imod H $$ %he with HP
    iapply HK $$ HP
  · imod H
    iapply H $$ %he

theorem physical_test {W : Conf Unit GF Exp Unit → iProp Unit GF} :
    wpPre β d W ≤ test β d := by
  rintro ⟨E, e, Q⟩
  simp only [test]
  refine wand_intro (pure_elim _ sep_elim_right fun h => sep_elim_left.trans ?_)
  rcases h with rfl | rfl
  · exact .rfl
  · rw [wpPre_of_toVal_none (e := stuck) rfl]
    iintro H
    ihave Hs := H $$ %() []
    · exact true_intro
    imod Hs with ⟨%hr, -⟩
    obtain ⟨obs, e', σ', ts, s⟩ := hr
    cases s


theorem body_test {G : Job → iProp Unit GF} :
    physical β d (obligations (claims d) G) (obligations (claims d) G) ≤ test β d := by
  rw [physical_eq, generators_iff closed]
  refine ⟨Lattice.image_le_iff.2 ?_, physical_test, fun a =>
    (CallSpec.call_empty a).trans false_elim⟩
  intro c
  cases c with
  | op => exact wand_intro ((pure_intro rfl).trans fupd_intro)
  | client =>
    refine wand_intro (pure_elim _ sep_elim_right fun h => ?_)
    rcases h with h | h <;> contradiction

theorem direct_test (G : Job → iProp Unit GF) :
    direct (claims d) β G client ∗ □ G op ⊢ fupd β d ⊤ ⊤ iprop(⌜False⌝) := by
  let W := physical β d (obligations (claims d) G) (obligations (claims d) G)
  let Q := (claims d).post G client
  have bound : W (⊤, stuck, Q) ⊢ fupd β d ⊤ ⊤ iprop(⌜False⌝) := by
    refine (body_test (⊤, stuck, Q)).trans ?_
    simp only [test, Q, claims]
    iintro H
    imod H $$ %(.inr rfl) with %h
    contradiction
  unfold direct
  refine wand_elim_left.trans ((wpPre_pure_step_elim (W := W) tick_step).trans ?_)
  change (∀ σ : Unit, stateInterp σ -∗ fupd β d ⊤ ⊤ iprop(stateInterp σ ∗ W (⊤, stuck, Q))) ⊢ _
  iintro H
  imod H $$ %() [] with ⟨-, Hw⟩
  · exact true_intro
  · iapply bound $$ Hw

/-- The top proposal is always generated. It supplies the precondition, but the
direct body at stuck cannot establish the client's impossible postcondition. -/
theorem direct_excludes (β : Bound Ordinal.{0})
    (d : Label Ordinal.{0} Unit GF U → iProp Unit GF) :
    ¬ (⊢ Lattice.known (direct (claims d) β) client) := by
  intro h
  have ht := Lattice.generated_top (V := direct (claims d) β)
  have htop : ⊢ direct (claims d) β ⊤ client :=
    h.trans (ht.known_le_apply client)
  have bad : ⊢ fupd β d ⊤ ⊤ iprop(⌜False⌝) := by
    refine Entails.trans ?_ (direct_test ⊤)
    refine emp_sep.2.trans (sep_mono htop ?_)
    rw [Lattice.pi_top_eq]
    iintro -
    imodintro
    itrivial
  exact fupd_soundness (b := ()) trivial (affine.trans bad)

theorem different (β : Bound Ordinal.{0})
    (d : Label Ordinal.{0} Unit GF U → iProp Unit GF) :
    (claims d).known β ∅ ≠ Lattice.known (direct (claims d) β) := by
  intro h
  apply direct_excludes β d
  rw [← h]
  exact original_client


/-- The cyclic permission is unavailable at every consistent proposal. Thus the
separation concerns specification strength and gives no execution of a stuck term. -/
theorem no_token {G : Job → iProp Unit GF} (h : (claims d).Consistent β ∅ G) : ¬ (⊢ G op) := by
  intro free
  have impossible : ⊢ fupd β d ⊤ ∅ iprop(⌜False⌝) := by
    have v := free.trans (h op)
    rw [Claims.valid_eq, empty_step] at v
    dsimp only [claims] at v
    rw [wpPre_of_toVal_none (e := stuck) rfl] at v
    imod v $$ [] [] %() [] with ⟨%hr, -⟩
    · itrivial
    · itrivial
    · exact true_intro
    · obtain ⟨obs, e', σ', ts, s⟩ := hr
      cases s
  exact fupd_soundness_mask (b := ()) trivial (affine.trans impossible)

end NoStepIndex.CallStudy.Separation

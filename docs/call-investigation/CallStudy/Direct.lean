import CallStudy.Contracts
import CallStudy.Rules

/-! A smaller proof rule. Put one obligation per runnable claim in the existing
guarded parameter. In particular, no context closure appears in the obligation. -/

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

open Language.Notation PrimStep

def obligations (A : Claims B GF U Expr Val C) (G : C → iProp B GF) :
    Conf B GF Expr Val → iProp B GF :=
  Lattice.image (fun c => (A.mask c, A.expr c, A.post G c))
    (fun c => iprop(⌜toVal (A.expr c) = none⌝ ∗ G c ∗ A.pre G c))

/-- The obligations characterize elimination of the whole licence, even over an
ambient library with callbacks. Claims about values require separate validation. -/
theorem licence_iff {g : Conf B GF Expr Val → iProp B GF} :
    pwpConf β (A.dec G) (A.relative J G) g ≤ pwpConf β (A.dec G) J g ↔
      obligations A G ≤ pwpConf β (A.dec G) J g := by
  constructor
  · intro h
    exact Lattice.image_le_iff.2 fun i => pure_elim _ sep_elim_left fun hn =>
      sep_elim_right.trans <| (A.gwp_run_post CallSpec.le_union_left subset_refl hn).trans
        (h (A.mask i, A.expr i, A.post G i))
  · have back (X Y : Conf B GF Expr Val → iProp B GF) (E e Q) :
        (A.licence G).spec X E e Q ⊢ (A.licence G).spec Y E e Q := .rfl
    intro h
    refine (close_at_target_iff (S := A.licence G) (back _ _)).2 ?_
    intro E e Q
    rw [Claims.licence_spec]
    iintro ⟨%i, HG, %hi, HP, HK⟩
    obtain ⟨rfl, hm, hn⟩ := hi
    iapply gwp_wand (Φ := A.post G i)
    isplitl [HG HP]
    · iapply gwp_mask_mono hm
      iapply Lattice.image_le_iff.1 h i
      iframe HG HP
      ipureintro
      exact hn
    · iexact HK

/-- Validity with only the declared triples as guarded assumptions. -/
def direct (A : Claims B GF U Expr Val C) (β : Bound Ordinal.{0}) (G : C → iProp B GF)
    (c : C) : iProp B GF :=
  iprop(A.pre G c -∗ wpPre β (A.dec G)
    (physical β (A.dec G) (obligations A G) (obligations A G))
    (A.mask c, A.expr c, A.post G c))

/-- After the first step, the client can run each claim via the ordinary base rule. -/
theorem run (A : Claims B GF U Expr Val C) (hn : toVal (A.expr c) = none) :
    G c ∗ A.pre G c ⊢ gwp β (A.dec G) ∅ (obligations A G) (obligations A G)
      (A.mask c) (A.expr c) (A.post G c) := by
  refine Entails.trans ?_ gwp_base
  unfold obligations
  refine Entails.trans ?_ (Lattice.le_image
    (ι := fun i => (A.mask i, A.expr i, A.post G i))
    (P := fun i => iprop(⌜toVal (A.expr i) = none⌝ ∗ G i ∗ A.pre G i)) c)
  exact emp_sep.2.trans (sep_mono_left (pure_intro hn))

theorem direct_eq :
    direct A β G c = iprop(A.pre G c -∗ pwp β (A.dec G) ∅ (obligations A G)
      (A.mask c) (A.expr c) (A.post G c)) := by
  unfold direct
  rw [physical_eq, ← empty_step]
  exact congrArg _ (Std.le_antisymm pwp_unfold.2 pwp_unfold.1)

/-- Plain proofs always suffice. -/
theorem plain_direct : A.plain β ∅ G c ⊢ direct A β G c := by
  rw [direct_eq]
  exact wand_mono_right gwp_of_pwp_bot

/-- Direct assumptions can be run by the exact design. -/
theorem direct_body_le :
    gwpConf β (A.dec G) ∅ (obligations A G) (obligations A G) ≤
      pwpConf β (A.dec G) (A.relative ∅ G) ⊥ := by
  have h : obligations A G ≤ pwpConf β (A.dec G) (A.relative ∅ G) ⊥ := by
    apply Lattice.image_le_iff.2
    intro i
    exact pure_elim _ sep_elim_left fun hn =>
      sep_elim_right.trans (A.gwp_run_post CallSpec.le_union_left subset_refl hn)
  exact Std.le_trans (fun ⟨_, _, _⟩ => gwp_of_empty)
    (Std.le_trans (Lattice.gupaco_monotone wpStep_monotone h)
      (Lattice.gpaco_gupaco wpStep_monotone wpClo_monotone))

theorem direct_valid : direct A β G c ⊢ valid A β G c := by
  unfold direct valid
  rw [physical_eq, body_eq]
  exact wand_mono_right (wpPre_monotone direct_body_le _)

/-- Independent soundness via ordinary parameterized coinduction, without licence closing. -/
theorem discharge_direct (h : G ≤ direct A β G) : G ≤ A.plain β ∅ G := by
  have step (i : C) : G i ∗ A.pre G i ⊢ pwp β (A.dec G) ∅ (obligations A G)
      (A.mask i) (A.expr i) (A.post G i) := by
    have hi : G i ⊢ direct A β G i := h i
    rw [direct_eq] at hi
    exact (sep_mono_left hi).trans wand_elim_left
  -- Include values in the candidate too. Only nonvalues were assumed after a step.
  let X := Lattice.image (fun i => (A.mask i, A.expr i, A.post G i))
    (fun i => iprop(G i ∗ A.pre G i))
  have hx : obligations A G ≤ X :=
    Lattice.image_le_iff.2 fun i => Std.le_trans sep_elim_right
      (Lattice.image_le_iff.1 (Std.le_refl X) i)
  have body : X ≤ pwpConf β (A.dec G) ∅ X :=
    Lattice.image_le_iff.2 fun i => (step i).trans (gwp_hyp_mono (fun _ => .rfl) hx)
  have closed : X ≤ pwpConf β (A.dec G) ∅ ⊥ := fun ⟨_, _, _⟩ => pwp_pcoind body
  exact fun i => wand_intro (Lattice.image_le_iff.1 closed i)

/-- Equality of consistent candidates is weaker than pointwise equality of validities. -/
theorem consistent_iff : G ≤ direct A β G ↔ A.Consistent β ∅ G := by
  refine ⟨fun h i => (h i).trans ?_, fun h i => (h.plain i).trans plain_direct⟩
  rw [← valid_eq]
  exact direct_valid

theorem direct_known_plain :
    Lattice.known (direct A β) c ⊢ A.plain β ∅ (Lattice.known (direct A β)) c :=
  discharge_direct Lattice.known_consistent c

/-- A proof method for the *original* canonical knowledge. Its user sees only a
physical WP with a list of obligations after a deterministic step. -/
theorem cofix_step (A : Claims B GF U Expr Val C) [Inhabited State]
    {P : iProp B GF} {e' : Expr} (hp : A.expr c -ᵖ-> e')
    (h : ∀ G, (P ⊢ G c) → P ⊢ A.pre G c -∗
      gwp β (A.dec G) ∅ (obligations A G) (obligations A G) (A.mask c) e' (A.post G c)) :
    P ⊢ known A β c := by
  refine Lattice.known_cofix fun G _ ih => Entails.trans ?_ direct_valid
  unfold direct
  rw [physical_eq]
  exact (h G ih).trans (wand_mono_right (wpPre_pure_step hp))

end NoStepIndex.CallStudy

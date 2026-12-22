import CallStudy.Frame
import CallStudy.Probe

/-! A single nonreturning check with three interfaces. At one canonical
proposal a previously discarded assumption reappears on its own. -/
noncomputable section
namespace NoStepIndex.CallStudy.Revival
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals
open Machine (free bound post rank)
open Opaque Opaque.Action Probe
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU Base CellGF WProp cellInv)

inductive Role where
  | client | source | target
open Role

abbrev Table := Role → WProp
abbrev neg (P : WProp) := iprop(P -∗ checkWP)

def request (X : Table) : Table
  | client => iprop(X source ∗ neg (X target))
  | source => X target
  | target => neg (X source)

abbrev jobs : Claims Base CellGF CellU Action Empty Role where
  dec _ := D
  pre := request
  expr _ := check
  mask _ := ⊤
  post _ _ := post

abbrev V := jobs.valid bound ∅
abbrev K := jobs.known bound ∅
abbrev E := Frame.evidence jobs bound

/-- The sole successor spins, so the first step already suffices. -/
theorem project {W : Conf Base CellGF Action Empty → WProp} :
    wpPre bound D W (⊤, check, post) ⊢ checkWP := by
  refine Entails.trans ?_ wpPre_gwp
  rw [wpPre_of_toVal_none (e := check) rfl, wpPre_of_toVal_none (e := check) rfl]
  iintro H %s Hs
  imod H $$ %s Hs with ⟨%ok, Hnext⟩
  imodintro
  isplitr
  · ipureintro
    exact ok
  iintro %obs %j %s' %es %h
  imod Hnext $$ %obs %j %s' %es %h with ⟨Hs, -, -⟩
  cases h
  imodintro
  isplitl [Hs]
  · iexact Hs
  isplitr
  · iapply gwp_of_pure_step_self forever
  · iempintro

theorem formula (X) (i) : V X i = neg (request X i) := by
  apply Std.le_antisymm _ (Claims.valid_of_plain (A := jobs) (c := i))
  unfold V
  rw [Claims.valid_eq, empty_step]
  exact wand_mono_right project

theorem forward (X : Table) : X source ⊢ V X target := by
  rw [formula]
  exact wand_intro wand_elim_right

theorem transport : ⊢ Frame.map V source target :=
  Frame.wrap fun X _ => sep_elim_right.trans (forward X)

theorem admitted : ⊢ E client := by
  refine Frame.introduce (V := V) (fun _ : Unit => client) (fun _ _ => iprop(emp))
    (fun _ _ _ _ => .rfl) ?_ (G := E) Lattice.generated_known ()
  intro X hx _ _
  rw [formula]
  have law : X source ⊢ X target :=
    emp_sep.2.trans ((sep_mono_left transport).trans (Frame.apply hx))
  exact wand_intro (emp_sep.1.trans ((sep_mono_left law).trans wand_elim_right))

theorem once : neg iprop(True) = checkWP :=
  Std.le_antisymm (sep_true_mpr.trans wand_elim_left) (wand_intro sep_elim_left)

theorem twice : neg checkWP = iprop(True) :=
  Std.le_antisymm true_intro (affine.trans wand_rfl)

abbrev bad := V (V (V ⊤))

theorem broken : bad source = iprop(True) ∧ bad target = checkWP := by
  simp only [bad, formula, request, Lattice.pi_top_eq, once, twice, and_self]

theorem rejected : ¬ (slot ⊢ K client) := by
  intro h
  have gen : Lattice.Generated V bad := Lattice.generated_top.apply.apply.apply
  have w := gen.known_le_apply client
  rw [formula, request, broken.1, broken.2, twice] at w
  exact insufficient D <| h.trans <| w.trans <|
    sep_emp.2.trans <| (sep_mono_right (emp_sep.2.trans
      (sep_mono true_intro true_intro))).trans wand_elim_left

theorem strict : K ≤ E ∧ ¬ E ≤ K :=
  ⟨Retain.includes, fun h => rejected (affine.trans (admitted.trans (h client)))⟩

/-- The free client claim has a real input and runs in the good state. -/
theorem usable : free ⊢ request E client := by
  have src : free ⊢ E source :=
    (Claims.known_of_plain (A := jobs) (c := source)
      (β := bound) (J := ∅) fun _ _ => wand_intro (sep_elim_left.trans authorized)).trans
        (Retain.includes (V := V) source)
  have upper : E source ⊢ V ⊤ source :=
    Std.le_trans (Lattice.generated_top (V := Retain.step V)).known_le_apply
      Lattice.inf_le_right source
  rw [formula, request, Lattice.pi_top_eq, once] at upper
  have tar := Retain.sound (V := V) target
  rw [formula, request] at tar
  have send : ⊢ neg (E source) := wand_intro (sep_elim_right.trans upper)
  have check : E target ⊢ checkWP :=
    tar.trans (sep_emp.2.trans ((sep_mono_right send).trans wand_elim_left))
  exact sep_emp.2.trans (sep_mono src (wand_intro (sep_elim_right.trans check)))

theorem accepted : request E client ⊢ checkWP :=
  emp_sep.2.trans ((sep_mono_left admitted).trans
    (Frame.run jobs bound (i := client)))

end NoStepIndex.CallStudy.Revival

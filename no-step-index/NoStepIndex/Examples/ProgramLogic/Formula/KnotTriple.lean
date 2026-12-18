module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial

/-! # Landin's knot with Iris's statement

Iris-Lean's Landin's knot (`Iris.HeapLang.Lib.LandinsKnot`, `wp_landinsKnot`) at the world of
`Examples/ProgramLogic/Formula/World.lean`, with a precondition `P : Val → Code level` and a
postcondition `Q : Val → Val → Code level`: `knot F` ties the functional `F` through a cell `l`,
which it sets to the function `λ x, F (!l) x` (`tied F l`), and returns that function. The cell's
invariant is `∃ f, l ↦ f ∗ □ ∀ v, known({{ P v }} f v {{ u, Q u v }})` (`knotCell`, with the
claims `fnClaim`).

The knot's rule comes from the functional's at every generated knowledge `G`
(`FunctionalRule`): from a persistent resource `R`, the claims of `f` at `G` at every argument,
and `P v`, the call `F f v` returns `Q · v` relative to `G`. Then the claim of the tied function
is known from `R` and the handle, by its first step (`tied_known`), and the knot's triple
`{{ P v }} knot F v {{ u, Q u v }}` is known from `R` (`knot_known`): at `G`, the cell is allocated
with its own handle, and the function read from it runs through the licence of `G`. Iris-Lean's
statement, whose precondition holds the triples of `F`, is the case where `R` is the known claims
of `F` (`functionalClaim`, `knot_spec`): Iris's premise
`∀ f v, {{ (∀ v', {{ P v' }} f v' {{ u, Q u v' }}) ∗ P v }} F f v {{ u, Q u v }}`, as known claims.
The factorial is a closed instance (`factorial_wp`, `factorial_safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.KnotTriple
open Formula.World Iris.Std.LawfulSet
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.KnotFactorial (factorial factorial_succ)

/-- Iris-Lean's `landinsKnot`: tie `f` through a cell `r` that holds the function calling `f` at
the content of `r`, and return that function. -/
def knot : Val := hl_val(λ f, let r := ref(λ x, x); r ← (λ x, f (!r) x); !r)

/-- The function that the knot of `F` stores in the cell `l`. -/
def tied (F : Val) (l : Loc) : Val := hl_val(λ x, v(&F) (!#l) x)

/-- The tied function, by its definition, to fold the reduct of the knot. -/
theorem tied_def (F : Val) (l : Loc) : tied F l = hl_val(λ x, v(&F) (!#l) x) := rfl

variable (P : Val → Code level) (Q : Val → Val → Code level)

/-- The claim of a function `f` at the argument `v`: `{{ P v }} f v {{ u, Q u v }}`. -/
abbrev fnClaim (f v : Val) : CallClaim :=
  World.tripleClaim NSet.univ hl(v(&f) v(&v)) (P v) fun u => Q u v

/-- The cell of the knot: `l` holds a function with its claims at every argument. -/
abbrev knotCell (l : Loc) : Code level := makeCell l Val (fnClaim P Q)

/-- The claim of the knot of `F` at the argument `v`: `{{ P v }} knot F v {{ u, Q u v }}`. -/
abbrev knotClaim (F v : Val) : CallClaim :=
  World.tripleClaim NSet.univ hl(v(&knot) v(&F) v(&v)) (P v) fun u => Q u v

/-- The claim of the functional `F` at the function `f` and the argument `v`, Iris-Lean's premise
of `wp_landinsKnot`: `{{ (□ ∀ v', {{ P v' }} f v' {{ u, Q u v' }}) ∗ P v }} F f v
{{ u, Q u v }}`. -/
abbrev functionalClaim (F f v : Val) : CallClaim :=
  World.tripleClaim NSet.univ hl(v(&F) v(&f) v(&v))
    ((Code.forallData fun v' : Val => Code.call (fnClaim P Q f v')).box.sep (P v)) fun u => Q u v

/-- The functional's rule at every generated knowledge `G`: from `□ R`, the claims of `f` at `G` at
every argument and `P v`, the call `F f v` returns `Q · v`, relative to `G`. -/
def FunctionalRule (R : WProp) (F : Val) : Prop :=
  ∀ G, World.Generated G → ∀ f v : Val,
    iprop(□ R ∗ □ (∀ v', G (fnClaim P Q f v')) ∗ (P v).pred G) ⊢
      level.gwpAt G (callsRelative level ∅ G) ⊥ ⊥ NSet.univ hl(v(&F) v(&f) v(&v))
        fun u => (Q u v).pred G

variable {P Q} {R : WProp} {F : Val}

/-- The tied function has its claims at every argument, from `□ R` and the handle of its cell:
after its first step it reads a function from the cell, whose claims at the generated knowledge the
cell gives, and the functional runs. -/
theorem tied_known (hF : FunctionalRule P Q R F) (l : Loc) (v : Val) :
    iprop(□ R ∗ (knotCell P Q l).handle NSet.univ) ⊢ World.known (fnClaim P Q (tied F l) v) := by
  refine theory.known_intro_pure_step_triple purePrimStep_beta fun G hG => ?_
  iintro ⟨#HR, #Hinv⟩ HP
  wp_expr_simp
  wp_bind
  imod (knotCell P Q l).handle_acc G (NSet.subset_univ _) $$ Hinv
      with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  iapply hF G hG f v
  isplitl []
  · iexact HR
  isplitl []
  · iexact Hf
  · iexact HP

/-- The knot's rule: from `□ R`, the knot of `F` has the triple `{{ P v }} knot F v {{ u, Q u v }}`
at every argument. At a generated knowledge `G`, after the first step, the cell is allocated with
its own handle, which gives the claims of the tied function (`tied_known`), and the function read
from the cell runs from `P v` through the licence of `G` (`gwp_run_triple`). -/
theorem knot_known (hF : FunctionalRule P Q R F) (v : Val) :
    □ R ⊢ World.known (knotClaim P Q F v) := by
  refine theory.known_intro_pure_step_triple
    (pure_step_app2 (fv := knot) (v₁ := F) (v₂ := v) rfl) fun G hG => ?_
  iintro #HR HP
  wp_bind
  wp_expr_simp
  wp_pures
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  rw [← tied_def]
  iapply gwp_store $$ Hl
  iintro Hl
  wp_pures
  imod (knotCell P Q l).handle_alloc_self G NSet.univ $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists tied F l
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iintro %v'
      iapply hG.known_le
      iapply tied_known hF l v'
      isplitl []
      · iexact HR
      · iexact Hinv
  imod (knotCell P Q l).handle_acc G (NSet.subset_univ _) $$ Hinv
      with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  iapply gwp_run_triple (E := NSet.univ) (e := hl(v(&f) v(&v))) (p := P v) (q := fun u => Q u v)
    CallSpec.le_union_left subset_refl rfl
  isplitl []
  · iapply Hf $$ %v
  isplitl [HP]
  · iexact HP
  · iintro %u Hu
    iexact Hu

/-- The known claims of the functional give its rule at every generated knowledge: what is known
carries into the generated knowledge, where the claim runs from its precondition. -/
theorem functionalRule_of_known (F : Val) :
    FunctionalRule P Q iprop(∀ f v, World.known (functionalClaim P Q F f v)) F :=
  fun G hG f v => by
    iintro ⟨#HR, #Hf, HP⟩
    iapply gwp_run_post_triple (E := NSet.univ) (e := hl(v(&F) v(&f) v(&v)))
      (p := (Code.forallData fun v' : Val => Code.call (fnClaim P Q f v')).box.sep (P v))
      (q := fun u => Q u v) CallSpec.le_union_left subset_refl rfl
    isplitl []
    · iapply hG.known_le
      iapply HR $$ %f %v
    isplitl []
    · iexact Hf
    · iexact HP

/-- Iris-Lean's statement of the knot (`wp_landinsKnot`): from the triples of the functional and
`P v`, the knot of `F` at `v` returns `Q · v`. -/
theorem knot_spec (F v : Val) :
    iprop((□ ∀ f v', World.known (functionalClaim P Q F f v')) ∗ (P v).pred World.known) ⊢
      wp NSet.univ hl(v(&knot) v(&F) v(&v)) fun u => (Q u v).pred World.known :=
  (sep_mono_left (knot_known (functionalRule_of_known F) v)).trans <|
    wand_elim (Theory.known_wp_triple NSet.univ _ (P v) fun u => Q u v)

/-! ## A closed instance: the factorial -/

/-- The functional of the factorial. -/
def factF : Val := hl_val(λ f n, if n = #0 then #1 else n * f (n - #1))

/-- The precondition of the factorial: the argument is a natural number. -/
abbrev natPre (v : Val) : Code level := Code.pure (∃ n : Nat, v = hl_val(#(n)))

/-- The postcondition of the factorial: at a natural number, the result is its factorial. -/
abbrev factPost (u v : Val) : Code level :=
  Code.pure (∀ n : Nat, v = hl_val(#(n)) → u = hl_val(#(factorial n)))

/-- Two natural numbers whose integer values are equal are equal. -/
theorem eq_of_val_eq {m n : Nat} (h : hl_val(#(m)) = hl_val(#(n))) : m = n := by
  simp at h
  omega

/-- The functional of the factorial has its triples at every function and argument: after its
first step, at a positive argument it runs the claim of the function at the predecessor. -/
theorem factF_known (f v : Val) :
    ⊢ World.known (functionalClaim natPre factPost factF f v) := by
  refine theory.known_intro_pure_step_triple
    (pure_step_app2 (fv := factF) (v₁ := f) (v₂ := v) rfl) fun G _ => ?_
  iintro - ⟨#Hf, %hv⟩
  obtain ⟨n, rfl⟩ := hv
  wp_expr_simp
  cases n with
  | zero =>
    wp_pures
    ipureintro
    intro m hm
    obtain rfl := eq_of_val_eq hm
    rfl
  | succ k =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    wp_bind
    iapply gwp_run_triple (E := NSet.univ) (e := hl(v(&f) #(k))) (p := natPre hl_val(#(k)))
      (q := fun u => factPost u hl_val(#(k))) CallSpec.le_union_left subset_refl rfl
    isplitl []
    · iapply Hf $$ %hl_val(#(k))
    isplitl []
    · ipureintro
      exact ⟨k, rfl⟩
    · iintro %u %hu
      obtain rfl := hu k rfl
      wp_pures
      ipureintro
      intro m hm
      obtain rfl := eq_of_val_eq hm
      rw [factorial_succ, Int.natCast_mul]

/-- The knot of the factorial at `#5` returns `#120` (`knot_spec`). -/
theorem factorial_wp :
    ⊢ wp NSet.univ hl(v(&knot) v(&factF) #5) (fun u => iprop(⌜u = hl_val(#120)⌝)) := by
  refine Entails.trans ?_ (pwp_mono (Φ := fun u => (factPost u hl_val(#5)).pred World.known)
    fun u => pure_mono fun hu => hu 5 rfl)
  refine Entails.trans ?_ (knot_spec (P := natPre) (Q := factPost) factF hl_val(#5))
  iintro -
  isplitl []
  · imodintro
    iintro %f %v
    iapply factF_known f v
  · ipureintro
    exact ⟨5, rfl⟩

/-- From every state no thread gets stuck, and the main thread returns `#120`. -/
theorem factorial_safe (σ : State) :
    Adequate hl(v(&knot) v(&factF) #5) σ (fun v => v = hl_val(#120)) :=
  pwp_adequacy_heap factorial_wp

end Formula.KnotTriple
end NoStepIndex

end

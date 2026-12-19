module

public import NoStepIndex.Tests.ProgramLogic.Formula.MixedWorld
public import NoStepIndex.Limits.Model.UpdateLimit
public import NoStepIndex.HeapLang.HeapLang

/-! # Claims of two libraries that mention each other

The calls and the stored updates with real resources: four claims of `client` mention each other
across the two libraries, each known by introduction at every generated knowledge, and the program
is safe and returns `#0` (`client_safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

namespace Tests.ProgramLogic.Formula.Integration
open NoStepIndex.Formula
open MixedWorld
open Limits.Model

/-! ## The program and the claims -/

/-- The reader of the cell `l`: `λ _, !l`. -/
def reader (l : Loc) : Val := hl_val(λ _, !#l)

/-- Allocate a cell holding `#0`, then call a reader of it. -/
def client : Exp := hl(let x := ref(#0); (λ _, !x) #())

/-- The code of the cell `l ↦ #0`: a native leaf. -/
abbrev cellCode (l : Loc) : Code level :=
  Code.native iprop(l ↦ hl_val(#0)) (fits_pointsTo 0 l (some hl_val(#0)))

/-- The code of the answer: the value is `#0`. -/
abbrev isZero (v : Val) : Code level :=
  Code.pure (v = hl_val(#0))

/-- The load of the cell `l` returns `#0`. -/
abbrev loadClaim (l : Loc) : CallClaim := Code.callClaim ⊤ hl(!#l) isZero

/-- The call of the reader of the cell `l` returns `#0`. -/
abbrev wrapperClaim (l : Loc) : CallClaim :=
  Code.callClaim ⊤ hl(&(reader l) #()) isZero

/-- The stored update at the full mask whose postcondition asks the claim of the wrapper. -/
abbrev wrapperUpdate (l : Loc) : Code level :=
  Code.storedUpdate ⊤ ⊤ (Code.call (wrapperClaim l))

/-- The allocation of a cell holding `#0` returns a location whose stored update is asked. -/
abbrev allocator : CallClaim :=
  Code.callClaim ⊤ hl(ref(#0)) fun v =>
    Code.existsData fun l : Loc => (Code.pure (v = hl_val(#l))).sep (wrapperUpdate l)

/-! ## The four claims -/

theorem load_known (l : Loc) : (cellCode l).handle ⊤ ⊢ known (loadClaim l) := by
  refine theory.known_of_wp fun G _ => ?_
  iintro #H
  imod (cellCode l).handle_acc G (NSet.subset_univ _) $$ H with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  rfl

/-- After the β-step the load is called through the licence, to which the known load carries. -/
theorem wrapper_known (l : Loc) :
    (cellCode l).handle ⊤ ⊢ known (wrapperClaim l) :=
  theory.known_intro_pure_step (e' := hl(!#l))
    purePrimStep_beta fun _ hG =>
      (load_known l).trans ((hG.known_le _).trans (pwp_of_callClaim rfl))

theorem wrapperUpdate_known (l : Loc) : l ↦ hl_val(#0) ⊢ (wrapperUpdate l).pred known :=
  theory.storedUpdate_intro fun G hG =>
    ((cellCode l).handle_alloc G ⊤).trans
      (fupd_mono ((wrapper_known l).trans (hG.known_le _)))

theorem allocator_known : ⊢ known allocator :=
  theory.known_of_wp fun G hG => by
    iintro -
    iapply gwp_alloc
    iintro %l Hl
    iexists l
    isplitr
    · ipureintro
      rfl
    · have h : l ↦ hl_val(#0) ⊢ (wrapperUpdate l).pred G :=
        (wrapperUpdate_known l).trans (hG.known_le _)
      iapply h $$ Hl

/-! ## The program at what is known -/

theorem client_wp : ⊢ wp ⊤ client fun v => iprop(⌜v = hl_val(#0)⌝) := by
  unfold client
  wp_bind
  iapply theory.known_wp_wand
  isplitl []
  · iapply allocator_known
  iintro %v ⟨%l, %hv, Hu⟩
  subst hv
  wp_pure
  wp_pure
  wp_pure
  rw [show hl_val(λ _, !#l) = reader l from rfl]
  imod theory.storedUpdate_elim ⊤ ⊤ _ $$ Hu with Hw
  iapply theory.known_wp ⊤ _ isZero $$ Hw

theorem client_safe (σ : State) : Adequate client σ (fun v => v = hl_val(#0)) :=
  pwp_adequacy_heap client_wp

/-! ## The limit

The knowledge where every claim is `True` is generated here: a stored update of `False` is not
eliminated at every generated knowledge, and a claim of a generated knowledge is not known. -/

example :
    ¬ ∀ G, theory.Generated G →
      (Code.storedUpdate ⊤ ⊤ (UpdateLimit.falseCode (L := level))).pred G ⊢
        level.fupdAt G ⊤ ⊤ iprop(False) :=
  UpdateLimit.not_storedUpdate_elim_generated theory

example : ¬ ∀ G, theory.Generated G → ∀ c, G c ⊢ known c := fun h =>
  fupd_soundness (b := unit) unit_valid <| true_intro.trans <|
    (h _ theory.generated_true _).trans <|
    theory.storedUpdate_elim ⊤ ⊤ (UpdateLimit.falseCode (L := level))

end Tests.ProgramLogic.Formula.Integration
end NoStepIndex

end

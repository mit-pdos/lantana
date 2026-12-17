module

public import NoStepIndex.Examples.ProgramLogic.Formula.MixedWorld
public import NoStepIndex.Examples.Model.Formula.UpdateLimit
public import NoStepIndex.HeapLang.HeapLang

/-! # Claims of two libraries that mention each other

The integration test of the calls and the stored updates at the world of
`Examples/ProgramLogic/Formula/MixedWorld.lean`, with real resources, for the program
`let x := ref #0 in (λ _, !x) #()` (`client`). Four claims mention each other across the two
libraries: the load of the cell, the call of its reader, proved through the provisional call of the
load, the stored update that gives the claim of the reader, deposited from the cell by allocating
its invariant under the update, and the allocation, whose postcondition asks that stored update.
Each is known by introduction at every generated knowledge, where the only change of knowledge is
that what is known carries into the generated knowledge; the program runs at what is known by the
two eliminations, and from the empty heap it is safe and returns `#0`. In this theory too the
knowledge where every claim is `True` is generated, so neither a stored update nor a claim of a
generated knowledge can be used as if it were known. See `docs/two-foundations.md` §5.

Main statements: `client_safe`, `client_wp`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals
open Formula.World (full)

namespace Formula.Integration
open MixedWorld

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
abbrev loadClaim (l : Loc) : CallClaim := Code.callClaim full hl(!#l) isZero

/-- The call of the reader of the cell `l` returns `#0`. -/
abbrev wrapperClaim (l : Loc) : CallClaim := Code.callClaim full hl(v(&(reader l)) #()) isZero

/-- The stored update at the full mask whose postcondition asks the claim of the wrapper. -/
abbrev wrapperUpdate (l : Loc) : Code level :=
  Code.storedUpdate full full (Code.call (wrapperClaim l))

/-- The allocation of a cell holding `#0` returns a location whose stored update is asked. -/
abbrev allocator : CallClaim :=
  Code.callClaim full hl(ref(#0)) fun v =>
    Code.existsData fun l : Loc => (Code.pure (v = hl_val(#l))).sep (wrapperUpdate l)

/-! ## The four claims -/

/-- The handle of the cell gives the known load: at every generated knowledge the load opens the
invariant. -/
theorem load_known (l : Loc) : (cellCode l).handle NSet.univ ⊢ known (loadClaim l) := by
  refine theory.known_of_plain fun G _ => ?_
  iintro #H
  imod (cellCode l).handle_acc G (level.nspace_subset_domain _) $$ H with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  rfl

/-- The handle of the cell gives the known call of the reader: after its β-step the load is called
provisionally, through the licence of the generated knowledge, to which the known load carries. -/
theorem wrapper_known (l : Loc) :
    (cellCode l).handle NSet.univ ⊢ known (wrapperClaim l) :=
  theory.known_intro_pure_step (e' := hl(!#l))
    purePrimStep_beta fun _ hG =>
      (load_known l).trans ((hG.known_le _).trans (pwp_of_callClaim rfl))

/-- The cell gives the known stored update: at every generated knowledge the update allocates the
invariant of the cell, whose handle gives the known wrapper, which carries into the generated
knowledge. -/
theorem wrapperUpdate_known (l : Loc) : l ↦ hl_val(#0) ⊢ (wrapperUpdate l).pred known :=
  theory.storedUpdate_intro fun G hG =>
    ((cellCode l).handle_alloc G NSet.infinite_univ).trans
      (fupd_mono ((wrapper_known l).trans (hG.known_le _)))

/-- The allocation is known: at every generated knowledge the fresh cell gives the known stored
update, which carries into the generated knowledge. -/
theorem allocator_known : ⊢ known allocator :=
  theory.known_of_plain fun G hG => by
    iintro -
    iapply gwp_alloc
    iintro %l Hl
    iexists l
    isplitr
    · ipureintro
      rfl
    · have h : l ↦ hl_val(#0) ⊢ (wrapperUpdate l).pred G :=
        (wrapperUpdate_known l).trans (hG.known_le _)
      iapply h
      iexact Hl

/-! ## The program at what is known -/

/-- The program returns `#0` at what is known: the known allocation runs, the stored update that it
returns runs at what is known, and the call of the reader that this gives runs. -/
theorem client_wp : ⊢ wp full client fun v => iprop(⌜v = hl_val(#0)⌝) := by
  unfold client
  hl_bind
  iapply theory.known_wp_wand
  isplitl []
  · iapply allocator_known
  iintro %v ⟨%l, %hv, Hu⟩
  subst hv
  hl_pure
  hl_pure
  hl_pure
  rw [show hl_val(λ _, !#l) = reader l from rfl]
  imod theory.storedUpdate_elim full full _ $$ Hu with Hw
  iapply theory.known_wp full _ isZero
  iexact Hw

/-- From the empty heap no thread of a reachable configuration of the program is stuck, and a value
that the main thread returns is `#0` (`client_wp`, `pwp_adequacy_heap`). -/
theorem client_safe (es' : List Exp) (σ' : State)
    (hsteps : ([client], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ ∀ v, es'.head? = some (ofVal v) → v = hl_val(#0) :=
  pwp_adequacy_heap client_wp es' σ' hsteps

/-! ## The limit

The knowledge where every claim is `True` is generated in this theory: a stored update of `False`
at the full mask is not eliminated at every generated knowledge (the theorem of
`Examples/Model/Formula/UpdateLimit.lean` at this theory), and a claim of a generated knowledge is
not known. -/

example :
    ¬ ∀ G, theory.Generated G →
      (Code.storedUpdate full full (UpdateLimit.falseCode (L := level))).pred G ⊢
        fupd domain (level.dec G) (masks.read full) (masks.read full) iprop(False) :=
  UpdateLimit.not_storedUpdate_elim_generated theory masks rfl

example : ¬ ∀ G, theory.Generated G → ∀ c, G c ⊢ known c := fun h =>
  fupd_soundness (b := unit) unit_valid <| true_intro.trans <|
    (h _ theory.generated_true _).trans <|
    theory.storedUpdate_elim full full (UpdateLimit.falseCode (L := level))

end Formula.Integration
end NoStepIndex

end

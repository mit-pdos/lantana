import NoStepIndex.Examples.ProgramLogic.Formula.MixedWorld
import NoStepIndex.Examples.Model.Formula.UpdateBoundary
import NoStepIndex.HeapLang.HeapLang

/-! # Claims of two libraries that mention each other

The integration test of the calls and the stored updates at the world of
`Examples/ProgramLogic/Formula/MixedWorld.lean`, with real resources, for the program
`let x := ref #0 in (λ _, !x) #()` (`client`). Four keys mention each other across the two
libraries: the load of the cell, the call of its reader, proved through the provisional call of the
load, the stored update that gives the claim of the reader, deposited from the cell by allocating
its invariant under the update, and the allocation, whose postcondition asks that stored update.
Each is known by introduction at every global knowledge, where the only change of knowledge is that
what is known carries into the global knowledge; the program runs at what is known by the two
eliminations, and from the empty heap it is safe and returns `#0`. In this theory too the knowledge
where every key is `True` is global, so neither a stored update nor a key of a global knowledge can
be used as if it were known. See `docs/two-foundations.md` §5.

Main statements: `client_safe`, `client_wp`. -/

noncomputable section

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

/-- The reader of the cell `x`: `λ _, !x`. -/
def reader (x : Loc) : Val := hl_val(λ _, !#x)

/-- Allocate a cell holding `#0`, then call a reader of it. -/
def client : Exp := hl(let x := ref(#0); (λ _, !x) #())

/-- The code of the cell `x ↦ #0`: a native leaf, with its meaning stated. -/
abbrev cell (x : Loc) : Encoded level :=
  (Encoded.native iprop(x ↦ hl_val(#0)) (fits_pointsTo 0 x (some hl_val(#0)))).stated
    fun _ => iprop(x ↦ hl_val(#0))

/-- The code of the answer: the value is `#0`. -/
abbrev isZero (v : Val) : Encoded level :=
  (Encoded.fact (v = hl_val(#0))).stated fun _ => iprop(⌜v = hl_val(#0)⌝)

/-- The load of the cell `x` returns `#0`. -/
abbrev load (x : Loc) : C := Encoded.claim full hl(!#x) isZero

/-- The call of the reader of the cell `x` returns `#0`. -/
abbrev wrapper (x : Loc) : C := Encoded.claim full hl(v(&(reader x)) #()) isZero

/-- The stored update at the full mask whose postcondition asks the claim of the wrapper. -/
abbrev deposit (x : Loc) : Encoded level :=
  Encoded.storedUpdate full full (Encoded.call (wrapper x))

/-- The allocation of a cell holding `#0` returns a location whose deposit is asked. -/
abbrev allocator : C :=
  Encoded.claim full hl(ref(#0)) fun v =>
    (Encoded.existsData fun x : Loc => (Encoded.fact (v = hl_val(#x))).sep (deposit x)).stated
      fun G => iprop(∃ x : Loc, ⌜v = hl_val(#x)⌝ ∗ (deposit x).pred G)

/-! ## The four keys -/

/-- The handle of the cell gives the known load: at every global knowledge the load opens the
invariant. -/
theorem load_known (x : Loc) : (cell x).handle NSet.univ ⊢ known (Claim.inject (load x)) := by
  refine theory.known_of_plain masks ∅ (e := hl(!#x)) fun G _ => ?_
  iintro #H
  imod (cell x).handle_acc G (nspace_subset_below (Rank.lt_succ 0)) $$ H with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  rfl

/-- The handle of the cell gives the known call of the reader: after its β-step the load is called
provisionally, through the licence of the global knowledge, to which the known load carries. -/
theorem wrapper_known (x : Loc) :
    (cell x).handle NSet.univ ⊢ known (Claim.inject (wrapper x)) :=
  theory.known_intro_pure_step masks ∅ (e' := hl(!#x))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun _ hG =>
      (load_known x).trans ((hG.known_le _).trans (pwp_of_claim masks ∅ rfl))

/-- The cell gives the known stored update: at every global knowledge the update allocates the
invariant of the cell, whose handle gives the known wrapper, which carries into the global
knowledge. -/
theorem deposit_known (x : Loc) : x ↦ hl_val(#0) ⊢ (deposit x).pred known :=
  theory.storedUpdate_intro masks fun G hG =>
    ((cell x).handle_alloc G NSet.infinite_univ).trans
      (fupd_mono ((wrapper_known x).trans (hG.known_le _)))

/-- The allocation is known: at every global knowledge the fresh cell gives the known stored
update, which carries into the global knowledge. -/
theorem allocator_known : ⊢ known (Claim.inject allocator) :=
  theory.known_of_plain masks ∅ (e := hl(ref(#0))) fun G hG => by
    iintro -
    iapply gwp_alloc
    iintro %x Hx
    iexists x
    isplitr
    · ipureintro
      rfl
    · have h : x ↦ hl_val(#0) ⊢ (deposit x).pred G := (deposit_known x).trans (hG.known_le _)
      iapply h
      iexact Hx

/-! ## The program at what is known -/

/-- The program returns `#0` at what is known: the known allocation runs, the stored update that it
returns runs at what is known, and the call of the reader that this gives runs. -/
theorem client_wp : ⊢ wp full client fun v => iprop(⌜v = hl_val(#0)⌝) := by
  unfold client
  hl_bind
  iapply gwp_wand
  isplitl []
  · iapply Encoded.execute (T := theory) (masks := masks) (J := ∅)
    iapply allocator_known
  iintro %v ⟨%x, %hv, Hu⟩
  subst hv
  hl_pure
  hl_pure
  hl_pure
  rw [show hl_val(λ _, !#x) = reader x from rfl]
  imod theory.storedUpdate_elim masks full full _ $$ Hu with Hw
  have run : (Encoded.call (L := level) (wrapper x)).pred known ⊢
      wp full hl(v(&(reader x)) #()) fun v => iprop(⌜v = hl_val(#0)⌝) :=
    Encoded.execute (T := theory) (masks := masks) (J := ∅) full hl(v(&(reader x)) #()) isZero
  iapply run
  iexact Hw

/-- From the empty heap no thread of a reachable configuration of the program is stuck, and a value
that the main thread returns is `#0` (`client_wp`, `pwp_adequacy_heap`). -/
theorem client_safe (es : List Exp) (σ : State)
    (hsteps : ([client], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#0) :=
  pwp_adequacy_heap client_wp es σ hsteps

/-! ## The boundary

The knowledge where every key is `True` is global in this theory: a stored update of `False` at the
full mask is not eliminated at every global knowledge (the theorem of
`Examples/Model/Formula/UpdateBoundary.lean` at this theory), and a key of a global knowledge is
not known. -/

example :
    ¬ ∀ G, theory.Global G →
      (Encoded.storedUpdate full full (UpdateBoundary.falseCode (L := level))).pred G ⊢
        fupd domain (level.dec G) (masks.read full) (masks.read full) iprop(False) :=
  UpdateBoundary.not_storedUpdate_elim_global theory masks rfl

example : ¬ ∀ G, theory.Global G → ∀ k, G k ⊢ known k := fun h =>
  fupd_soundness (b := unit) unit_valid <| true_intro.trans <| (h _ theory.global_true _).trans <|
    theory.storedUpdate_elim masks full full (UpdateBoundary.falseCode (L := level))

end Formula.Integration
end NoStepIndex

end

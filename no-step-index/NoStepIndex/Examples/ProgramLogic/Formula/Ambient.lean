module

public import NoStepIndex.Examples.ProgramLogic.Formula.ImportReader
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient

/-! # Stored code that calls an ambient operation, at a level and at the level above

The formula language at an ambient call specification, at the world of
`Examples/ProgramLogic/Formula/World.lean`, with the programs of
`Examples/ProgramLogic/Knowledge/Ambient.lean`. Against the operation `ambient f` (a call `f #n`
returns `#(n + 1)`), the claims of `twice f` are known at `level` (`twice_known`), and the reader
of a cell that holds a value with those claims runs (`read_wp`). The level of the rank `1` above,
with the same ambient specification, imports that reader (`call_above`). For `f = incrV`, which
implements the operation, the judgment is closed against the empty specification
(`main_closed`, `CallSpec.pwp_close`), and adequacy applies (`main_safe`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula.Ambient
open Formula.World
open Knowledge.Ambient (incrSpec twice twice_spec incrV incr_step)
open Formula.ImportReader (level1 above full_above)
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-! ## The operation and the stored code -/

/-- The ambient call specification: a call `f #n` returns `#(n + 1)`. -/
abbrev ambient (f : Val) : CallSpec Logic (IName Ordinal.{0}) Exp Val := incrSpec f

/-- The ambient specification preserves fitting at every rank. -/
instance instFitsAtAmbient (f : Val) (b : Ordinal.{0}) : (ambient f).FitsAt b where
  fits _ _ _ _ _ ha := Fits.exists fun _ => (fits_emp _).sep
    ((fits_pure _ _).sep (Fits.forall fun _ => (fits_pure _ _).wand (ha.2 _)))

/-- The postcondition "the value is `#(n + 2)`", a code of a fact. -/
abbrev plusTwo (n : Int) (v : Val) : Encoded level := Encoded.fact (v = hl_val(#((n + 2 : Int))))

theorem plusTwo_read (G : Know) (n : Int) :
    (fun v => level.eval G (plusTwo n v).form) = fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝) :=
  funext fun v => (plusTwo n v).read G

/-- The claim of a value that adds two: the call `g #n` returns `#(n + 2)`. -/
abbrev addTwo (g : Val) (n : Int) : C := Encoded.claim full hl(v(&g) #n) (plusTwo n)

theorem twice_known (f : Val) (n : Int) : ⊢ level.known (ambient f) (addTwo (twice f) n) :=
  claims.known_of_plain fun G _ => by
    change ⊢ pwp domain (claims.dec G) (ambient f) ⊥ domain hl(v(&(twice f)) #n)
      (fun v => level.eval G (plusTwo n v).form)
    rw [plusTwo_read]
    exact twice_spec f n

/-- The cell: `l` holds a value `g` next to the claims `addTwo g n` at every `n`. -/
abbrev cell (l : Loc) : Encoded level := makeCell l Int addTwo

/-- The claim of the reader of the cell: `(!#l) #n` returns `#(n + 2)`. -/
abbrev readClaim (l : Loc) (n : Int) : C := Encoded.claim full hl((!#l) #n) (plusTwo n)

theorem read_wp (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢
      level.wp (ambient f) full hl((!#l) #n) (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := by
  iintro #H
  hl_bind
  imod (cell l).handle_acc (level.known (ambient f)) (sub _) $$ H with ⟨⟨%g, Hl, #Hg⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists g
    isplitl [Hl]
    · iexact Hl
    · iexact Hg
  imodintro
  have exec : level.known (ambient f) (addTwo g n) ⊢ level.wp (ambient f) full hl(v(&g) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := Encoded.execute _ _ _
  iapply exec
  iapply Hg $$ %n

theorem read_plain (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢ level.plainWp (ambient f) (readClaim l n) := by
  rw [Level.plainWp_eq, plusTwo_read]
  exact read_wp f l n

/-! ## The level above -/

theorem call_above (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢ (level1 (ambient f)).wp (ambient f) full hl((!#l) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := by
  rw [← plusTwo_read (level.known (ambient f))]
  exact (read_plain f l n).trans <|
    ((above (ambient f)).import_plain (CallSpec.le_refl _) (readClaim l n)).trans
      ((above (ambient f)).run _)

theorem cell_alloc_above (f : Val) (l : Loc) :
    l ↦ twice f ⊢ fupd (level1 (ambient f)).domain
      ((level1 (ambient f)).claims.dec ((level1 (ambient f)).known (ambient f)))
      ((level1 (ambient f)).mask full) ((level1 (ambient f)).mask full)
      ((cell l).handle NSet.univ) := by
  refine Entails.trans ?_ (((cell l).handle_alloc (level.known (ambient f))
    NSet.infinite_univ).trans
      (((above (ambient f)).subWorld ((level1 (ambient f)).known (ambient f))).fupd_mask
        ((above (ambient f)).mask full)))
  iintro Hl
  iexists twice f
  isplitl [Hl]
  · iexact Hl
  · imodintro
    iintro %n
    iapply twice_known f n

/-! ## The program -/

/-- Store `twice f` in a cell and call the content of the cell at `#0`. -/
def main (f : Val) : Exp := hl(let l := ref(v(&(twice f))); (!l) #0)

theorem main_wp (f : Val) :
    ⊢ (level1 (ambient f)).wp (ambient f) full (main f) (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod cell_alloc_above f l $$ Hl with #H
  iapply gwp_wand
  isplitl []
  · iapply call_above f l 0
    iexact H
  iintro %v %hv
  ipureintro
  exact hv

/-- The program of `incrV`, closed: its judgment against `ambient incrV` is one against the empty
specification (`CallSpec.pwp_close`, at the implementation `incr_step`). -/
theorem main_closed :
    ⊢ pwp (level1 (ambient incrV)).domain
      ((level1 (ambient incrV)).claims.dec ((level1 (ambient incrV)).known (ambient incrV)))
      ∅ ⊥ (level1 (ambient incrV)).domain (main incrV) (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  have h := (main_wp incrV).trans <| (gwp_mono_iface CallSpec.le_union_left).trans <|
    CallSpec.pwp_close incr_step
  rwa [full_above] at h

/-- From the empty heap no thread of `main incrV` is stuck, and if the main thread returns, it
returns `#2`. -/
theorem main_safe (es : List Exp) (σ : State)
    (hsteps : ([main incrV], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#2) :=
  pwp_adequacy_heap (φ := fun v => v = hl_val(#2)) main_closed es σ hsteps

end Formula.Ambient
end NoStepIndex

end

end

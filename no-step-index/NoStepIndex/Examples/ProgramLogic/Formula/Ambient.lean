import NoStepIndex.Examples.ProgramLogic.Formula.ImportReader
import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient

/-! # Stored code that calls an ambient operation, at a level and at the level above

The formula language at an ambient call specification (`ProgramLogic/Formula/`), at the HeapLang
world of the examples (`Examples/ProgramLogic/Formula/World.lean`), with the programs of
`Examples/ProgramLogic/Knowledge/Ambient.lean`:

1. **The operation.** `ambient f` is `Knowledge.Ambient.incrSpec f`: a call `f #n` returns
   `#(n + 1)`. It preserves fitting at every rank (`instFitsAtAmbient`).
2. **Stored code, known against it.** The claim `addTwo g n` says that `g #n` returns
   `#(n + 2)`. The claims about `Knowledge.Ambient.twice f`, which calls `f` twice, are known at
   `level` against `ambient f` (`twice_known`). The code `cell l` holds a value with its claims
   `addTwo`; its reader `(!#l) #n` returns `#(n + 2)` at what is known against `ambient f`
   (`read_wp`), which is the plain weakest precondition of the claim `readClaim l n`
   (`read_plain`).
3. **The level above.** `level1 f`, the level of the rank `1` above `level` with the ambient
   specification `ambient f` (`Level.above`, the algebras of `Formula.ImportReader`), imports the
   claim of the reader against the same specification (`call_above`, by
   `Level.Above.import_plain` and `Level.Above.run`). The program `main f` stores `twice f` in a
   cell of the lower level, allocated below and moved up (`cell_alloc_above`), and calls the
   reader (`main_wp`).
4. **The closing.** For `f = incrV`, which implements the operation
   (`Knowledge.Ambient.incr_step`), the judgment of `main incrV` above is one against the empty
   specification (`main_closed`, `CallSpec.pwp_close`), to which adequacy applies: from the empty
   heap no thread is stuck and the main thread returns `#2` (`main_safe`). -/

noncomputable section

namespace NoStepIndex
namespace Formula.Ambient
open Formula.World
open Knowledge.Ambient (incrSpec twice twice_spec incrV incr_step)
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-! ## The operation and the stored code -/

/-- **The ambient call specification**: a call `f #n` returns `#(n + 1)`. -/
abbrev ambient (f : Val) : CallSpec Logic (IName Ordinal.{0}) Exp Val := incrSpec f

/-- The ambient specification preserves fitting at every rank. -/
instance instFitsAtAmbient (f : Val) (b : Ordinal.{0}) : (ambient f).FitsAt b where
  fits _ _ _ _ _ ha := Fits.exists fun _ => (fits_pure _ _).sep (ha.2 _)

/-- The postcondition "the value is `#(n + 2)`", a code of a fact. -/
abbrev plusTwo (n : Int) (v : Val) : Encoded level := Encoded.fact (v = hl_val(#((n + 2 : Int))))

/-- The postcondition reads as the fact, at every knowledge. -/
theorem plusTwo_read (G : Know) (n : Int) :
    (fun v => level.eval G (plusTwo n v).form) = fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝) :=
  funext fun v => (plusTwo n v).read G

/-- **The claim of a value that adds two**: the call `g #n` returns `#(n + 2)`. -/
abbrev addTwo (g : Val) (n : Int) : C := Encoded.claim full hl(v(&g) #n) (plusTwo n)

/-- **The stored code is known against the operation**: the plain weakest precondition of
`addTwo (twice f) n` at every global knowledge is `Knowledge.Ambient.twice_spec`. -/
theorem twice_known (f : Val) (n : Int) : ⊢ level.known (ambient f) (addTwo (twice f) n) :=
  claims.known_of_plain fun G _ => by
    show ⊢ pwp domain (claims.dec G) (ambient f) ⊥ domain hl(v(&(twice f)) #n)
      (fun v => level.eval G (plusTwo n v).form)
    rw [plusTwo_read]
    exact twice_spec f n

/-- **The cell**: `l` holds a value `g` next to the claims `addTwo g n` at every `n`. -/
abbrev cell (l : Loc) : Encoded level := makeCell l Int addTwo

/-- The claim of the reader of the cell: `(!#l) #n` returns `#(n + 2)`. -/
abbrev readClaim (l : Loc) (n : Int) : C := Encoded.claim full hl((!#l) #n) (plusTwo n)

/-- **The reader runs** at what is known against the operation: open the cell, load, close, and
run the known claim of the value (`Encoded.execute`). -/
theorem read_wp (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢
      level.wp (ambient f) full hl((!#l) #n) (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := by
  show _ ⊢ pwp domain (claims.dec (level.known (ambient f))) (ambient f) ⊥ domain _ _
  iintro #H
  hl_bind
  imod (cell l).inv_acc (level.known (ambient f)) (sub _) $$ H with ⟨⟨%g, Hl, #Hg⟩, Hclose⟩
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

/-- The reader as the plain weakest precondition of its claim. -/
theorem read_plain (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢ level.plainWp (ambient f) (readClaim l n) := by
  show _ ⊢ level.wp (ambient f) full hl((!#l) #n)
    (fun v => level.eval (level.known (ambient f)) (plusTwo n v).form)
  rw [plusTwo_read]
  exact read_wp f l n

/-! ## The level above -/

/-- **The level above**: the level of the rank `1` above `level` with the ambient specification
`ambient f`, made from the algebras of the rank `1`. -/
abbrev level1 (f : Val) : Level Mask Exp Val sig Base GF (Rank.succ (0 : Ordinal.{0})) :=
  level.above (ambient f) ImportReader.algebras1 (Rank.lt_succ 0)

/-- The level `level1 f` is above `level`. -/
theorem above (f : Val) : level.Above (ambient f) (level1 f) := level.above_above _ _ _

/-- The full mask is read above as the domain above. -/
theorem full_above (f : Val) : (level1 f).mask full = (level1 f).domain :=
  level.above_mask_eq (ambient f) ImportReader.algebras1 (Rank.lt_succ 0) rfl

/-- **The reader runs above**, against the same specification: its plain weakest precondition
below is imported (`Level.Above.import_plain`) and runs (`Level.Above.run`). -/
theorem call_above (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢ (level1 f).wp (ambient f) full hl((!#l) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := by
  rw [← plusTwo_read (level.known (ambient f))]
  exact (read_plain f l n).trans <|
    ((above f).import_plain (CallSpec.le_refl _) (readClaim l n)).trans ((above f).run _)

/-- **Allocate the cell below**, holding `twice f`, at what is known against the operation, and
move the update up (`Level.Above.subWorld`). -/
theorem cell_alloc_above (f : Val) (l : Loc) :
    l ↦ twice f ⊢ fupd (level1 f).domain ((level1 f).claims.dec ((level1 f).known (ambient f)))
      ((level1 f).mask full) ((level1 f).mask full) ((cell l).handle NSet.univ) := by
  refine Entails.trans ?_ (((cell l).inv_alloc (level.known (ambient f))
    NSet.infinite_univ).trans
      (((above f).subWorld ((level1 f).known (ambient f))).fupd_mask ((above f).mask full)))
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

/-- **The program returns `#2`** above, against the operation. -/
theorem main_wp (f : Val) :
    ⊢ (level1 f).wp (ambient f) full (main f) (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  show ⊢ pwp (level1 f).domain ((level1 f).claims.dec ((level1 f).known (ambient f))) (ambient f)
    ⊥ ((level1 f).mask full) (main f) _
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

/-- **The program of `incrV`, closed**: its judgment against `ambient incrV` is one against the
empty specification (`CallSpec.pwp_close`, at the implementation `incr_step`). -/
theorem main_closed :
    ⊢ pwp (level1 incrV).domain ((level1 incrV).claims.dec ((level1 incrV).known (ambient incrV)))
      ∅ ⊥ (level1 incrV).domain (main incrV) (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  have h := (main_wp incrV).trans <| (gwp_mono_iface CallSpec.le_union_left).trans <|
    CallSpec.pwp_close incr_step
  rwa [full_above] at h

/-- **Adequacy**: from the empty heap no thread of `main incrV` is stuck, and if the main thread
returns, it returns `#2`. -/
theorem main_safe (es : List Exp) (σ : State)
    (hsteps : ([main incrV], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#2) :=
  pwp_adequacy_heap (φ := fun v => v = hl_val(#2)) main_closed es σ hsteps

end Formula.Ambient
end NoStepIndex

end

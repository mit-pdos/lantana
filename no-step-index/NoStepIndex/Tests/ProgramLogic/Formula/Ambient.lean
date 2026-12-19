module

public import NoStepIndex.Tests.ProgramLogic.Formula.ImportReader
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Ambient

/-! # A stored program that calls an ambient operation, at a level and at the level above

The programs of `Knowledge/Ambient.lean` on codes, against an ambient specification: imported at
the level of rank `1` above (`call_above`), and imported against the empty specification, where
each ambient call is a run of a claim known above (`twice_known_above`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Formula.Ambient
open NoStepIndex.Formula
open Formula.World Iris.Std.LawfulSet
open Knowledge.Ambient (incrSpec twice twice_spec incr incr_step incr_wp)
open Formula.ImportReader (theoryAt level1 above theory1)
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-! ## The operation and the stored program -/

/-- The ambient call specification: a call `f #n` returns `#(n + 1)`. -/
abbrev ambient (f : Val) : CallSpec Base GF Exp Val := incrSpec f

instance ambient_preservesFits (f : Val) (b : Ordinal.{0}) : (ambient f).PreservesFits b where
  fits _ _ _ _ _ ha := Fits.exists fun _ => (fits_emp _).sep
    ((fits_pure _ _).sep (Fits.forall fun _ => (fits_pure _ _).wand (ha _)))

/-- The postcondition "the value is `#(n + 2)`", a code of a fact. -/
abbrev plusTwo (n : Int) (v : Val) : Code level := Code.pure (v = hl_val(#((n + 2 : Int))))

/-- The claim of a value that adds two: the call `g #n` returns `#(n + 2)`. -/
abbrev addTwo (g : Val) (n : Int) : CallClaim := Code.callClaim ⊤ hl(&g #n) (plusTwo n)

theorem twice_known (f : Val) (n : Int) :
    ⊢ (theoryAt (ambient f)).known (addTwo (twice f) n) :=
  (theoryAt (ambient f)).known_of_wp fun _ _ => twice_spec f n

/-- The cell: `l` holds a value `g` next to the claims `addTwo g n` at every `n`. -/
abbrev cell (l : Loc) : Code level := makeCell l Int addTwo

theorem read_wp (f : Val) (l : Loc) (n : Int) :
    (cell l).handle ⊤ ⊢ (theoryAt (ambient f)).wp ⊤ hl((!#l) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := by
  iintro #H
  wp_bind
  imod (cell l).handle_acc (theoryAt (ambient f)).known (NSet.subset_univ _) $$ H
    with ⟨⟨%g, Hl, #Hg⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists g
    isplitl [Hl]
    · iexact Hl
    · iexact Hg
  imodintro
  iapply (theoryAt (ambient f)).known_wp ⊤ _ (plusTwo n)
  iapply Hg $$ %n

/-! ## The level above -/

theorem call_above (f : Val) (l : Loc) (n : Int) :
    (cell l).handle ⊤ ⊢ (theory1 (ambient f)).wp ⊤ hl((!#l) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) :=
  (read_wp f l n).trans <|
    ((above (ambient f)).import_plain (theory1 (ambient f)) (CallSpec.le_refl _) ⊤ _
      (plusTwo n)).trans ((above (ambient f)).known_wp (theory1 (ambient f)) _ _ _)

theorem cell_alloc_above (f : Val) (l : Loc) :
    l ↦ twice f ⊢ (level1 (ambient f)).fupdAt (theory1 (ambient f)).known ⊤ ⊤
      ((cell l).handle ⊤) := by
  refine Entails.trans ?_ (((cell l).handle_alloc (theoryAt (ambient f)).known ⊤).trans
      (((above (ambient f)).fupdLe (theory1 (ambient f)).known).fupd_le _ _ _))
  iintro Hl
  iexists twice f
  isplitl [Hl]
  · iexact Hl
  · imodintro
    iintro %n
    iapply twice_known f n

/-! ## The program -/

/-- Store `twice f` in a cell and call the content of the cell at `#0`. -/
def main (f : Val) : Exp := hl(let l := ref(&(twice f)); (!l) #0)

theorem main_wp (f : Val) :
    ⊢ (theory1 (ambient f)).wp ⊤ (main f)
      (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  unfold main
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  imod cell_alloc_above f l $$ Hl with #H
  iapply gwp_wand
  isplitl []
  · iapply call_above f l 0 $$ H
  iintro %v %hv
  ipureintro
  exact hv

theorem main_closed :
    ⊢ (level1 (ambient incr)).gwpAt (theory1 (ambient incr)).known ∅ ⊥ ⊥ ⊤ (main incr)
      (fun v => iprop(⌜v = hl_val(#2)⌝)) :=
  (main_wp incr).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans <|
    CallSpec.pwp_close incr_step

theorem main_safe (σ : State) : Adequate (main incr) σ (fun v => v = hl_val(#2)) :=
  pwp_adequacy_heap main_closed

/-! ## The ambient calls run by claims known above -/

/-- The theory of the calls at the level above, against the empty specification. -/
abbrev closedTheory : Theory (level1 (ambient incr)) :=
  callsTheory (level1 (ambient incr)) ∅

/-- The claim above that the call `incr #n` at the empty mask returns `#(n + 1)`. -/
abbrev incrClaim (n : Int) : (level1 (ambient incr)).Local (calls Exp Val) :=
  Code.callClaim (L := level1 (ambient incr)) ∅ hl(&incr #n)
    fun v => Code.pure (v = hl_val(#((n + 1 : Int))))

theorem incr_known (n : Int) : ⊢ closedTheory.known (incrClaim n) :=
  closedTheory.known_of_wp fun _ _ => incr_wp n

/-- Each call of `ambient incr` is a run of a claim known above. -/
theorem ambient_le
    (G : Formula.Claim nodes asks (Carrier Base GF (Rank.succ (0 : Ordinal.{0}))) → WProp) :
    ambient incr ≤ closedTheory.knownRuns G ∪ ∅ := by
  refine CallSpec.le_trans (fun _ _ _ _ => ?_) CallSpec.le_union_left
  iintro ⟨%n, -, %he, HQ⟩
  obtain ⟨rfl, -, hv⟩ := he
  iapply closedTheory.knownRuns_spec_of_known
  isplitl []
  · iapply incr_known n
  isplitr
  · ipureintro
    exact ⟨empty_subset, hv⟩
  · iexact HQ

theorem twice_known_above (n : Int) :
    ⊢ closedTheory.known
      (level.promoteCall (theoryAt (ambient incr)).known (Rank.succ 0) (addTwo (twice incr) n)) :=
  (twice_known incr n).trans <|
    (above (ambient incr)).import_known (theoryAt (ambient incr)) closedTheory
      (fun G _ => ambient_le G) _

theorem twice_above (n : Int) :
    ⊢ closedTheory.wp ⊤ hl(&(twice incr) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) :=
  (twice_known_above n).trans ((above (ambient incr)).known_wp closedTheory _ _ _)

/-- No closing is needed: the weakest precondition above is against the empty specification. -/
theorem twice_safe (n : Int) (σ : State) :
    Adequate hl(&(twice incr) #n) σ (fun v => v = hl_val(#((n + 2 : Int)))) :=
  pwp_adequacy_heap (twice_above n)

end Tests.ProgramLogic.Formula.Ambient
end NoStepIndex

end

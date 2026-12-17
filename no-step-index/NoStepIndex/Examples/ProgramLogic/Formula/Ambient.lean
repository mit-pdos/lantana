import NoStepIndex.Examples.ProgramLogic.Formula.ImportReader
import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient

/-! # Stored code that calls an ambient operation, at a level and at the level above

The formula language at an ambient call specification, at the world of
`Examples/ProgramLogic/Formula/World.lean`, with the programs of
`Examples/ProgramLogic/Knowledge/Ambient.lean`. Against the operation `ambient f` (a call `f #n`
returns `#(n + 1)`), the claims of `twice f` are known in the theory of the calls at `level`
(`twice_known`), and the reader of a cell that holds a value with those claims runs (`read_wp`).
The theory of the level of the rank `1` above, with the same ambient specification, imports that
reader (`call_above`). For `f = incrV`, which implements the operation, the judgment is closed
against the empty specification (`main_closed`, `CallSpec.pwp_close`), and adequacy applies
(`main_safe`). A theory above against the empty specification, whose mask map reads the codes as
the names of the rank `0` they are, knows that `incrV #n` returns `#(n + 1)` at the empty mask;
so each ambient call below is a run of a claim known above, and the known claims of `twice incrV`
are imported against the empty specification (`twice_known_above`, `twice_safe`).

Main statements: `main_safe`, `twice_known_above`, `twice_safe`. -/

noncomputable section

namespace NoStepIndex
namespace Formula.Ambient
open Formula.World
open Knowledge.Ambient (incrSpec twice twice_spec incrV incr_step)
open Formula.ImportReader (theoryAt level1 above masks1 theory1 full_above)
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
instance instFitsAtAmbient (f : Val) (b : Ordinal.{0}) : (ambient f).PreservesFits b where
  fits _ _ _ _ _ ha := Fits.exists fun _ => (fits_emp _).sep
    ((fits_pure _ _).sep (Fits.forall fun _ => (fits_pure _ _).wand (ha.2 _)))

/-- The postcondition "the value is `#(n + 2)`", a code of a fact. -/
abbrev plusTwo (n : Int) (v : Val) : Encoded level := Encoded.fact (v = hl_val(#((n + 2 : Int))))

/-- The claim of a value that adds two: the call `g #n` returns `#(n + 2)`. -/
abbrev addTwo (g : Val) (n : Int) : C := Encoded.claim full hl(v(&g) #n) (plusTwo n)

theorem twice_known (f : Val) (n : Int) :
    ⊢ (theoryAt (ambient f)).known (Claim.inject (addTwo (twice f) n)) :=
  (theoryAt (ambient f)).known_of_plain masks (ambient f) fun _ _ => twice_spec f n

/-- The cell: `l` holds a value `g` next to the claims `addTwo g n` at every `n`. -/
abbrev cell (l : Loc) : Encoded level := makeCell l Int addTwo

/-- The claim of the reader of the cell: `(!#l) #n` returns `#(n + 2)`. -/
abbrev readClaim (l : Loc) (n : Int) : C := Encoded.claim full hl((!#l) #n) (plusTwo n)

theorem read_wp (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢ (theoryAt (ambient f)).wp masks (ambient f) full hl((!#l) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) := by
  iintro #H
  hl_bind
  imod (cell l).handle_acc (theoryAt (ambient f)).known (sub _) $$ H
    with ⟨⟨%g, Hl, #Hg⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists g
    isplitl [Hl]
    · iexact Hl
    · iexact Hg
  imodintro
  have exec : (theoryAt (ambient f)).known (Claim.inject (addTwo g n)) ⊢
      (theoryAt (ambient f)).wp masks (ambient f) full hl(v(&g) #n)
        (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) :=
    Encoded.execute _ _ _
  iapply exec
  iapply Hg $$ %n

theorem read_plain (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢ (theoryAt (ambient f)).plainWp masks (ambient f) (readClaim l n) :=
  read_wp f l n

/-! ## The level above -/

theorem call_above (f : Val) (l : Loc) (n : Int) :
    (cell l).handle NSet.univ ⊢ (theory1 (ambient f)).wp masks1 (ambient f) full hl((!#l) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) :=
  (read_plain f l n).trans <|
    ((above (ambient f)).import_plain (theory1 (ambient f)) (masks.le_above _)
      (CallSpec.le_refl _) (readClaim l n)).trans
      ((above (ambient f)).run (theory1 (ambient f)) masks1 (ambient f) _)

theorem cell_alloc_above (f : Val) (l : Loc) :
    l ↦ twice f ⊢ fupd (level1 (ambient f)).domain
      ((level1 (ambient f)).dec (theory1 (ambient f)).known) (masks1.read full)
      (masks1.read full) ((cell l).handle NSet.univ) := by
  refine Entails.trans ?_ (((cell l).handle_alloc (theoryAt (ambient f)).known
    NSet.infinite_univ).trans
      (((above (ambient f)).subWorld (theory1 (ambient f)).known).fupd_mask
        (masks.le_above _ full)))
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
    ⊢ (theory1 (ambient f)).wp masks1 (ambient f) full (main f)
      (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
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
      ((level1 (ambient incrV)).dec (theory1 (ambient incrV)).known)
      ∅ ⊥ (level1 (ambient incrV)).domain (main incrV) (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  have h := (main_wp incrV).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans <|
    CallSpec.pwp_close incr_step
  rwa [full_above] at h

/-- From the empty heap no thread of `main incrV` is stuck, and if the main thread returns, it
returns `#2`. -/
theorem main_safe (es : List Exp) (σ : State)
    (hsteps : ([main incrV], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#2) :=
  pwp_adequacy_heap (φ := fun v => v = hl_val(#2)) main_closed es σ hsteps

/-! ## The ambient calls run by claims known above -/

/-- The masks of the rank `0`, read at the rank `1` as the sets of names they are. -/
abbrev masksBelow : MaskMap (Rank.succ (0 : Ordinal.{0})) Mask :=
  ⟨fun E => E.val, fun E => E.property.trans (below_mono (Rank.le_succ _))⟩

/-- The theory of the calls above `level` at what is known against `ambient incrV`, with the masks
of the rank `0`, against the empty specification. -/
abbrev theoryBelow : Theory (level1 (ambient incrV)) :=
  callsTheory (level1 (ambient incrV)) masksBelow ∅

/-- The empty mask. -/
abbrev empty : Mask := ⟨NSet.empty, NSet.empty_subset _⟩

/-- The claim above that the call `incrV #n` at the empty mask returns `#(n + 1)`. -/
abbrev incrClaim (n : Int) :
    Args (calls Mask Exp Val) (Carrier Base GF (Rank.succ (0 : Ordinal.{0})))
      (U (Carrier Base GF (Rank.succ (0 : Ordinal.{0})))) :=
  Encoded.claim (L := level1 (ambient incrV)) empty hl(v(&incrV) #n)
    fun v => Encoded.fact (v = hl_val(#((n + 1 : Int))))

theorem incr_wp {S : NSet (IName Ordinal.{0})} {d : Label Ordinal.{0} Base GF U → Logic}
    {E : NSet (IName Ordinal.{0})} (n : Int) :
    ⊢ pwp S d ∅ ⊥ E hl(v(&incrV) #n) (fun v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)) := by
  unfold incrV
  hl_pures
  hl_value
  ipureintro
  rfl

theorem incr_known (n : Int) : ⊢ theoryBelow.known (Claim.inject (incrClaim n)) :=
  theoryBelow.known_of_plain masksBelow ∅ fun _ _ => incr_wp n

/-- Each call of `ambient incrV` is a run of a claim known above. -/
theorem ambient_le (G : Claim sig asks (Carrier Base GF (Rank.succ (0 : Ordinal.{0}))) → Logic) :
    ambient incrV ≤ theoryBelow.knownRuns masksBelow G ∪ ∅ := by
  refine CallSpec.le_trans (fun _ _ _ _ => ?_) CallSpec.le_union_left
  rw [Claims.family_runOne_spec]
  iintro ⟨%n, -, %he, HQ⟩
  iexists incrClaim n
  isplitl []
  · iapply incr_known n
  isplitr
  · ipureintro
    exact ⟨he.1, NSet.empty_subset _, he.2.2⟩
  · iintro %v Hv
    have hpost : (level1 (ambient incrV)).eval G (callPost (incrClaim n) v) ⊢
        iprop(⌜v = hl_val(#((n + 1 : Int)))⌝) :=
      (BiEntails.of_eq (Encoded.eval_callPost_claim G _ _ _ v)).1
    iapply HQ
    iapply hpost
    iexact Hv

/-- The claims of `twice incrV`, known below against `ambient incrV`, are known above against the
empty specification: the ambient calls below are runs of claims known above
(`Level.Above.import_known`). -/
theorem twice_known_above (n : Int) :
    ⊢ theoryBelow.known (Claim.inject
      (level.promoteCall (theoryAt (ambient incrV)).known _ (addTwo (twice incrV) n))) :=
  (twice_known incrV n).trans <|
    (above (ambient incrV)).import_known (theoryAt (ambient incrV)) theoryBelow
      (show masks.Le masksBelow from fun _ => NSet.Subset.refl _) (fun G _ => ambient_le G) _

theorem twice_above (n : Int) :
    ⊢ theoryBelow.wp masksBelow ∅ full hl(v(&(twice incrV)) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) :=
  (twice_known_above n).trans ((above (ambient incrV)).run theoryBelow masksBelow ∅ _)

/-- From the empty heap no thread of `twice incrV #n` is stuck, and if the main thread returns, it
returns `#(n + 2)`: the judgment above is against the empty specification from the start. -/
theorem twice_safe (n : Int) (es : List Exp) (σ : State)
    (hsteps : ([hl(v(&(twice incrV)) #n)], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧
      ∀ v, es.head? = some (ofVal v) → v = hl_val(#((n + 2 : Int))) :=
  pwp_adequacy_heap (S := (level1 (ambient incrV)).domain)
    (φ := fun v => v = hl_val(#((n + 2 : Int))))
    ((twice_above n).trans (pwp_mono_fupdLe (FUpdLe.refl _ _) (CallSpec.le_refl _)
      (below_mono (Rank.le_succ _)))) es σ hsteps

end Formula.Ambient
end NoStepIndex

end

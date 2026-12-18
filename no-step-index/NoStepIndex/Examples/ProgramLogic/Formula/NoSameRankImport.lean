module

public import NoStepIndex.Examples.ProgramLogic.Formula.World

/-! # No import within one rank

The witness of a limit of `docs/two-foundations.md` §5: a plain weakest precondition over a smaller
domain and decoder gives a known claim when the domain and decoder at every generated knowledge
extend them (`Theory.known_of_fupdLe`), and the smaller ones cannot be those at what is known in the
same theory. At the world of `Examples/ProgramLogic/Formula/World.lean`, the code `boxCode` reads as
`True` at the top knowledge `top`, which is generated, and as a known claim with the postcondition
`False` at what is known; an invariant of it allocated at the top knowledge would give that claim
from nothing (`not_fupdLe_top`). A proof is parametric in the generated knowledge it is given, and
two generated knowledges have two decoders. So the import of a plain weakest precondition at a
knowledge needs a higher rank (`Level.Above.import_plain`).

Main statements: `not_fupdLe_top`, `not_decAgree_top`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.NoSameRankImport
open Formula.World
open Iris Iris.BI Iris.ProofMode ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-- The claim of `#()` at the full mask, with the postcondition `False`. -/
abbrev falseClaim : CallClaim := World.callClaim full hl(#()) fun _ => Code.pure False

/-- The code of the persistent claim `falseClaim`: the ask of the call claim under `□`. -/
abbrev boxCode : Code level :=
  (Code.call falseClaim).box

/-- No closed weakest precondition has the postcondition `False`, at any decoder
(`pwp_adequacy_heap`). -/
theorem not_pwp_false {d : Label Ordinal.{0} Base GF U → WProp}
    (h : ⊢ pwp domain d ∅ ⊥ domain hl(#()) (fun _ => iprop(⌜False⌝))) : False :=
  (pwp_adequacy_heap (S := domain) (φ := fun _ => False)
    h [hl(#())] (default : State) .refl).2 hl_val(#()) rfl

theorem dec_boxCode (G : Know) :
    level.dec G ⟨0, boxCode.form⟩ = iprop(□ G falseClaim) := by
  change level.interp G 0 boxCode.form = _
  rw [level.interp_self]
  exact boxCode.read G

/-- The decoders at what is known and at the top knowledge disagree on any set of names that
holds a name of the rank `0`. -/
theorem not_decAgree_top (S : NSet (IName Ordinal.{0})) {n : Name} (hn : S (0, n)) :
    ¬DecAgree S (level.dec World.known) (level.dec top) := by
  intro h
  have hd := h (0, n) ⟨0, (Code.call (L := level) falseClaim).form⟩ hn rfl
  change level.interp World.known 0 _ ⊣⊢ level.interp top 0 _ at hd
  rw [level.interp_self, level.interp_self,
    (Code.call falseClaim).read World.known, (Code.call falseClaim).read top] at hd
  exact not_pwp_false (d := level.dec World.known)
    (true_intro.trans <| hd.2.trans (theory.known_plain falseClaim))

/-- The world at the top knowledge does not extend the world at what is known: the invariant of
`boxCode`, allocated at the top knowledge from nothing, would be opened with the reading at what
is known. -/
theorem not_fupdLe_top : ¬FUpdLe domain (level.dec World.known) domain (level.dec top) := by
  intro ext
  have acc : boxCode.handle NSet.univ ⊢
      fupd domain (level.dec top) domain (NSet.diff domain (nspace 0 NSet.univ))
        iprop(□ World.known falseClaim ∗ (□ World.known falseClaim -∗
          fupd domain (level.dec top) (NSet.diff domain (nspace 0 NSet.univ)) domain emp)) :=
    dec_boxCode World.known ▸
      ext.inv_acc (c := ⟨0, boxCode.form⟩) (sub NSet.univ) (sub NSet.univ)
  have use : World.known falseClaim ⊢ pwp domain (level.dec top) ∅ ⊥ domain hl(#())
      (fun _ => iprop(⌜False⌝)) :=
    (theory.known_plain falseClaim).trans
      (pwp_mono_fupdLe ext (CallSpec.le_refl _) (NSet.Subset.refl _))
  apply not_pwp_false (d := level.dec top)
  refine Entails.trans ?_ ((fupd_mono use).trans fupd_gwp)
  iintro _
  imod boxCode.handle_alloc (N := NSet.univ) top PredInfinite.true $$ [] with #HI
  · imodintro
    itrivial
  imod acc $$ HI with ⟨#HK, Hclose⟩
  imod Hclose $$ [] with _
  · iexact HK
  imodintro
  iexact HK

end Formula.NoSameRankImport
end NoStepIndex

end

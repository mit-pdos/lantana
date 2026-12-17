import NoStepIndex.Examples.ProgramLogic.Formula.World

/-! # No import of the world at what is known at the same rank

The witness of a limit of `docs/two-foundations.md` §5: a plain weakest precondition over a
smaller world gives a known claim when every global world extends the smaller one
(`Theory.known_of_subWorld`), and the smaller world cannot be the world at what is known in the
same theory. At the world of `Examples/ProgramLogic/Formula/World.lean`, the code `boxCode` reads
as `True` at the top knowledge `top`, which is global, and as a known claim with the
postcondition `False` at what is known; an invariant of it allocated at the top knowledge would
give that claim from nothing (`not_subWorld_top`). A proof is parametric in the global
knowledge it is given, and the worlds of two global knowledges are two worlds. So the import of
a closed world needs a higher rank (`Level.Above.import_plain`).

Main statements: `not_subWorld_top`, `not_decAgree_top`. -/

noncomputable section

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
abbrev falseClaim : C := Encoded.claim (L := level) full hl(#()) fun _ => Encoded.fact False

/-- The code of the persistent claim `falseClaim`: a call leaf in the persistence modality. The
meaning is stated. -/
abbrev boxCode : Encoded level :=
  (Encoded.call falseClaim).box.stated fun G => iprop(□ G (Claim.inject falseClaim))

/-- No closed weakest precondition has the postcondition `False`, at any decoder
(`pwp_adequacy_heap`). -/
theorem not_pwp_false {d : Label Ordinal.{0} Base GF U → Logic}
    (h : ⊢ pwp domain d ∅ ⊥ domain hl(#()) (fun _ => iprop(⌜False⌝))) : False :=
  (pwp_adequacy_heap (S := domain) (φ := fun _ => False)
    h [hl(#())] (default : State) .refl).2 hl_val(#()) rfl

theorem dec_boxCode (G : Know) :
    level.dec G ⟨0, boxCode.form⟩ = iprop(□ G (Claim.inject falseClaim)) := by
  show level.interp G 0 boxCode.form = _
  rw [level.interp_self]
  exact boxCode.read G

/-- The decoders at what is known and at the top knowledge disagree on any set of names that
holds a name of the rank `0`. -/
theorem not_decAgree_top (T : NSet (IName Ordinal.{0})) {n : Name} (hn : T (0, n)) :
    ¬DecAgree T (level.dec World.known) (level.dec top) := by
  intro h
  have a := h (0, n) ⟨0, (Encoded.call (L := level) falseClaim).form⟩ hn rfl
  change level.interp World.known 0 _ ⊣⊢ level.interp top 0 _ at a
  rw [level.interp_self, level.interp_self,
    (Encoded.call falseClaim).read World.known, (Encoded.call falseClaim).read top] at a
  exact not_pwp_false (d := level.dec World.known)
    (true_intro.trans <| a.2.trans (theory.run masks ∅ falseClaim))

/-- The world at the top knowledge does not extend the world at what is known: the invariant of
`boxCode`, allocated at the top knowledge from nothing, would be opened with the reading at what
is known. -/
theorem not_subWorld_top : ¬FUpdLe domain (level.dec World.known) domain (level.dec top) := by
  intro ext
  have alloc : iprop(□ top (Claim.inject falseClaim)) ⊢
      fupd domain (level.dec top) domain domain (boxCode.handle NSet.univ) :=
    boxCode.handle_alloc top NSet.infinite_univ
  have acc : boxCode.handle NSet.univ ⊢
      fupd domain (level.dec top) domain (NSet.diff domain (nspace 0 NSet.univ))
        iprop(□ World.known (Claim.inject falseClaim) ∗ (□ World.known (Claim.inject falseClaim) -∗
          fupd domain (level.dec top) (NSet.diff domain (nspace 0 NSet.univ)) domain emp)) :=
    dec_boxCode World.known ▸
      ext.inv_acc (c := ⟨0, boxCode.form⟩) (sub NSet.univ) (sub NSet.univ)
  have use : World.known (Claim.inject falseClaim) ⊢ pwp domain (level.dec top) ∅ ⊥ domain hl(#())
      (fun _ => iprop(⌜False⌝)) :=
    (theory.run masks ∅ falseClaim).trans
      (pwp_mono_fupdLe ext (CallSpec.le_refl _) (NSet.Subset.refl _))
  apply not_pwp_false (d := level.dec top)
  refine Entails.trans ?_ ((fupd_mono use).trans fupd_gwp)
  iintro _
  imod alloc $$ [] with #HI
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

module

public import NoStepIndex.Tests.ProgramLogic.Formula.World

/-! # No import within one rank

The witness of a limit of `docs/two-foundations.md` §5: a plain weakest precondition under a bound
`β₀` at a decoder `d` gives a known claim when, at every generated knowledge, the masked updates
under `β₀` at `d` are masked updates under the bound of the level at the decoder of that knowledge
(`Theory.known_of_fupdLe`), and `β₀` and `d` cannot be the bound of the level and the decoder at
what is known in the same theory. At the world of `Tests/ProgramLogic/Formula/World.lean`, the
code `boxCode` reads as `True` at the top knowledge `top`, which is generated, and as a known claim
with the postcondition `False` at what is known; an invariant of it allocated at the top knowledge
would give that claim from nothing (`not_fupdLe_top`), and the two decoders disagree under every
bound that contains the rank `0` (`not_decAgree_top`). A proof is parametric in the generated
knowledge it is given, and two generated knowledges have two decoders. So the import of a plain
weakest precondition at a knowledge needs a higher rank (`Level.Above.import_plain`).

Main statements: `not_fupdLe_top`, `not_decAgree_top`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Limits.ProgramLogic.NoSameRankImport
open NoStepIndex.Formula
open Tests.ProgramLogic.Formula
open Tests.ProgramLogic.Formula.World Iris.Std.LawfulSet
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-- The claim of `#()` at the full mask, with the postcondition `False`. -/
abbrev falseClaim : CallClaim := World.callClaim NSet.univ hl(#()) fun _ => Code.pure False

/-- The code of the persistent claim `falseClaim`: the ask of the call claim under `□`. -/
abbrev boxCode : Code level :=
  (Code.call falseClaim).box

/-- No closed weakest precondition of `#()` has the postcondition `False`, under the bound of the
level at any decoder (`pwp_adequacy_heap`). -/
theorem not_pwp_false {d : Label Ordinal.{0} Base GF U → WProp}
    (h : ⊢ pwp level.bound d ∅ ⊥ NSet.univ hl(#()) (fun _ => iprop(⌜False⌝))) : False :=
  (pwp_adequacy_heap (σ := default) (φ := fun _ => False) h).result .refl

theorem dec_boxCode (G : Know) :
    level.dec G ⟨0, boxCode.form⟩ = iprop(□ G falseClaim) := by
  change level.interp G 0 boxCode.form = _
  rw [level.interp_self]
  exact boxCode.read G

/-- The decoders at what is known and at the top knowledge disagree under every bound that
contains the rank `0`. -/
theorem not_decAgree_top (β : Bound Ordinal.{0}) [RankIn 0 β] :
    ¬DecAgree β (level.dec World.known) (level.dec top) := by
  intro h
  have hd := h ⟨0, (Code.call (L := level) falseClaim).form⟩ inferInstance
  change level.interp World.known 0 _ ⊣⊢ level.interp top 0 _ at hd
  rw [level.interp_self, level.interp_self,
    (Code.call falseClaim).read World.known, (Code.call falseClaim).read top] at hd
  exact not_pwp_false (d := level.dec World.known)
    (true_intro.trans <| hd.2.trans (theory.known_wp NSet.univ hl(#()) fun _ => Code.pure False))

/-- The world at the top knowledge does not extend the world at what is known: the invariant of
`boxCode`, allocated at the top knowledge from nothing, would be opened with the reading at what
is known. -/
theorem not_fupdLe_top :
    ¬FUpdLe level.bound (level.dec World.known) level.bound (level.dec top) := by
  intro ext
  have acc : boxCode.handle NSet.univ ⊢
      level.fupdAt top NSet.univ (NSet.univ \ NSet.univ)
        iprop(□ World.known falseClaim ∗ (□ World.known falseClaim -∗
          level.fupdAt top (NSet.univ \ NSet.univ) NSet.univ emp)) :=
    boxCode.handle_eq _ ▸ dec_boxCode World.known ▸ ext.invAt_acc boxCode.form subset_refl
  have use : World.known falseClaim ⊢ level.gwpAt top ∅ ⊥ ⊥ NSet.univ hl(#())
      (fun _ => iprop(⌜False⌝)) :=
    (theory.known_wp NSet.univ hl(#()) fun _ => Code.pure False).trans
      (pwp_mono_fupdLe ext (CallSpec.le_refl _) subset_refl)
  apply not_pwp_false (d := level.dec top)
  refine Entails.trans ?_ ((fupd_mono use).trans fupd_gwp)
  iintro _
  imod boxCode.handle_alloc top NSet.univ $$ [] with #HI
  · imodintro
    itrivial
  imod acc $$ HI with ⟨#HK, Hclose⟩
  imod Hclose $$ HK with _
  imodintro
  iexact HK

end Limits.ProgramLogic.NoSameRankImport
end NoStepIndex

end

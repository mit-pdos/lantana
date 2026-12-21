module

public import NoStepIndex.Tests.ProgramLogic.Formula.World

/-! # No import within one rank

A plain weakest precondition gives a known claim when its masked updates are among those of every
generated knowledge (`Theory.known_of_fupdLe`); those at what is known are not. At the world of
`Tests/ProgramLogic/Formula/World.lean`, `boxCode` reads as `True` at the top knowledge, which is
generated, and as a claim with the postcondition `False` at what is known, so the two decoders
disagree (`not_decAgree_top`) and the masked updates at what is known are not among those at the
top (`not_fupdLe_top`). So the import needs a higher rank (`Level.Above.import_plain`). -/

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
abbrev falseClaim : CallClaim := World.callClaim ⊤ hl(#()) fun _ => Code.pure False

/-- The code of the persistent claim `falseClaim`: the ask of the call claim under `□`. -/
abbrev boxCode : Code level :=
  (Code.call falseClaim).box

theorem not_pwp_false {d : Label Ordinal.{0} Base GF U → WProp}
    (h : ⊢ pwp level.bound d ∅ ⊥ ⊤ hl(#()) (fun _ => iprop(⌜False⌝))) : False :=
  (pwp_adequacy_heap (σ := default) (φ := fun _ => False) h).result .refl

theorem dec_boxCode (G : Know) :
    level.dec G ⟨0, boxCode.form⟩ = iprop(□ G falseClaim) := by
  change level.interp G 0 boxCode.form = _
  rw [level.interp_self]
  exact boxCode.read G

theorem not_decAgree_top (β : Bound Ordinal.{0}) [RankIn 0 β] :
    ¬DecAgree β (level.dec World.known) (level.dec top) := by
  intro h
  have hd := h ⟨0, (Code.call (L := level) falseClaim).form⟩ inferInstance
  change level.interp World.known 0 _ ⊣⊢ level.interp top 0 _ at hd
  rw [level.interp_self, level.interp_self,
    (Code.call falseClaim).read World.known, (Code.call falseClaim).read top] at hd
  exact not_pwp_false (d := level.dec World.known)
    (true_intro.trans <| hd.2.trans (theory.known_wp ⊤ hl(#()) fun _ => Code.pure False))

/-- The invariant of `boxCode`, allocated at the top knowledge from nothing, would be opened with
the reading at what is known. -/
theorem not_fupdLe_top :
    ¬FUpdLe level.bound (level.dec World.known) level.bound (level.dec top) := by
  intro ext
  have acc : boxCode.handle ⊤ ⊢
      level.fupdAt top ⊤ (⊤ \ ⊤)
        iprop(□ World.known falseClaim ∗ (□ World.known falseClaim -∗
          level.fupdAt top (⊤ \ ⊤) ⊤ emp)) :=
    boxCode.handle_eq _ ▸ dec_boxCode World.known ▸ ext.invAt_acc boxCode.form subset_refl
  have use : World.known falseClaim ⊢ level.gwpAt top ∅ ⊥ ⊥ ⊤ hl(#())
      (fun _ => iprop(⌜False⌝)) :=
    (theory.known_wp ⊤ hl(#()) fun _ => Code.pure False).trans
      (pwp_mono_fupdLe ext (CallSpec.le_refl _) subset_refl)
  apply not_pwp_false (d := level.dec top)
  refine Entails.trans ?_ ((fupd_mono use).trans fupd_gwp)
  iintro _
  imod boxCode.handle_alloc top ⊤ $$ [] with #HI
  · imodintro
    itrivial
  imod acc $$ HI with ⟨#HK, Hclose⟩
  imod Hclose $$ HK with _
  imodintro
  iexact HK

end Limits.ProgramLogic.NoSameRankImport
end NoStepIndex

end

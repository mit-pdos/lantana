import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown

/-! # No import of the world at what is known at the same rank

A plain weakest precondition over a smaller world gives a known claim when every global world
extends the smaller one (`Claims.known_of_subWorld`). The smaller world cannot be the world at
what is known of the same level, a limit of `docs/two-foundations.md` §5: at the HeapLang world of
the formula language (`Examples/ProgramLogic/Formula/World.lean`), the world at the top knowledge
`top`, which is global (`PlainNotKnown.global_top`,
`Examples/ProgramLogic/Formula/PlainNotKnown.lean`), does not extend the world at what is known
(`not_subWorld_top`), and the two decoders disagree on every set of names that holds a name of
the rank `0` (`not_decAgree_top`). So the import of a closed world needs a higher rank, where the
names of the lower world are read by its final decoder at every knowledge above (`Level.subWorld`,
`Level.Above.import_plain`, `ProgramLogic/Formula/Import.lean`).

**The witness.** The claim `falseClaim` is about the value `#()`, at the full mask, with the
postcondition `False`; no closed weakest precondition satisfies it (`not_pwp_false`, by
adequacy). The code `boxCode` reads as `□ G falseClaim` at a global knowledge `G`: a call leaf in
the persistence modality.

* At `top` the code reads as `True`, so its invariant is allocated from nothing. At what is known
  it reads as the known claim of `falseClaim`, which runs to a weakest precondition with the
  postcondition `False`. If the world at `top` extended the world at what is known, the invariant
  allocated at `top` would be opened by the decoder at what is known, and give that weakest
  precondition from nothing: `not_subWorld_top`.
* For the same reason the two decoders do not agree on the label of the code: one reads it as
  `True`, the other as a known claim that cannot hold (`not_decAgree_top`).

**The theory.** What is known is not a fixed point of the validity in general
(`docs/two-foundations.md`, §5), and a proof is parametric in the global knowledge it is given:
it may not assume that a global knowledge reads a claim as what is known does. The worlds of two
global knowledges are two worlds: here what is known and `top` read one name in two ways, and the
world at `top` does not contain the world at what is known. A known claim is a statement about
every one of them; the world at what is known is one among them, and its theorems are imported
into the others only from a rank above, where its names are read by the final decoder at every
knowledge.

| Statement | Here |
|---|---|
| the claim with the postcondition `False`, the code of its claim | `falseClaim`, `boxCode` |
| no closed weakest precondition has the postcondition `False` | `not_pwp_false` |
| the decoders at what is known and at `top` disagree at the rank `0` | `not_decAgree_top` |
| **the world at `top` does not extend the world at what is known** | `not_subWorld_top` | -/

noncomputable section

namespace NoStepIndex
namespace Formula.NoSameRankImport
open Formula.World Formula.PlainNotKnown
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
  (Encoded.call falseClaim).box.stated fun G => iprop(□ G falseClaim)

/-- **No closed weakest precondition has the postcondition `False`**, at any decoder: from the
empty heap, `#()` returns, and its value would satisfy `False` (`pwp_adequacy_heap`). -/
theorem not_pwp_false {d : Label Ordinal.{0} Base GF U → Logic}
    (h : ⊢ pwp domain d ∅ ⊥ domain hl(#()) (fun _ => iprop(⌜False⌝))) : False :=
  (pwp_adequacy_heap (S := domain) (d := d) (φ := fun _ => False)
    h [hl(#())] (default : State) .refl).2 hl_val(#()) rfl

/-- The label of the code `boxCode`, read at a global knowledge, is the persistent claim. -/
theorem dec_boxCode {G : Know} (hG : Global G) :
    claims.dec G ⟨0, .inr boxCode.form⟩ = iprop(□ G falseClaim) := by
  show level.interp G 0 boxCode.form = _
  rw [level.interp_self]
  exact boxCode.read G hG

/-- **The decoders at what is known and at `top` disagree** on any set of names that holds a name
of the rank `0`: at the label of the call leaf of `falseClaim`, one reads the known claim, the
other `True`, and the known claim cannot hold. -/
theorem not_decAgree_top (T : NSet (IName Ordinal.{0})) {n : Name} (hn : T (0, n)) :
    ¬DecAgree T (claims.dec World.known) (claims.dec top) := by
  intro h
  have a := h (0, n) ⟨0, .inr (Encoded.call (L := level) falseClaim).form⟩ hn rfl
  change level.interp World.known 0 _ ⊣⊢ level.interp top 0 _ at a
  rw [level.interp_self, level.interp_self,
    (Encoded.call falseClaim).read World.known level.global_known,
    (Encoded.call falseClaim).read top global_top] at a
  exact not_pwp_false (d := claims.dec World.known)
    (true_intro.trans <| a.2.trans (level.run falseClaim))

/-- **The world at `top` does not extend the world at what is known.** At `top` the invariant of
`boxCode` is allocated from nothing; the extension would open it with the reading at what is
known, the known claim of `falseClaim`, which runs to a weakest precondition with the
postcondition `False`. -/
theorem not_subWorld_top : ¬SubWorld domain (claims.dec World.known) domain (claims.dec top) := by
  intro ext
  have alloc : iprop(□ top falseClaim) ⊢
      fupd domain (claims.dec top) domain domain (boxCode.handle NSet.univ) :=
    boxCode.inv_alloc global_top NSet.infinite_univ
  have acc : boxCode.handle NSet.univ ⊢
      fupd domain (claims.dec top) domain (NSet.diff domain (nspace 0 NSet.univ))
        iprop(□ World.known falseClaim ∗ (□ World.known falseClaim -∗
          fupd domain (claims.dec top) (NSet.diff domain (nspace 0 NSet.univ)) domain emp)) :=
    dec_boxCode level.global_known ▸
      ext.inv_acc (c := ⟨0, .inr boxCode.form⟩) (sub NSet.univ) (sub NSet.univ)
  have use : World.known falseClaim ⊢ pwp domain (claims.dec top) ∅ ⊥ domain hl(#())
      (fun _ => iprop(⌜False⌝)) :=
    (level.run falseClaim).trans (pwp_weaken ext (Iface.le_refl _) (NSet.Subset.refl _))
  apply not_pwp_false (d := claims.dec top)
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

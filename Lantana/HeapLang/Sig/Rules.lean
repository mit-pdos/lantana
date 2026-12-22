/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Basic

/-! # The rules of the weakest precondition at a signature

Iris-Lean's structural rules of the weakest precondition at the words of a signature, at a
knowledge `G` and hypotheses `r g`, so that each serves `S.glwpAt G r g`, `S.lwpAt G`, `S.lwp`
and the goal of a loop. The words are reducible, so the judgment's own rules
(`Lantana/ProgramLogic/WeakestPre/WeakestPre.lean`) apply to them as they are, and so do HeapLang's
laws and tactics; these are the rules a user names at the signature. The judgment at no
hypothesis serves at any (`Sig.glwp_of_lwp`); the masked updates at the mask of the goal are those
of `G`, the fancy one (`Sig.glwp_fupd`, `Sig.fupd_glwp`) and the model one (`Sig.glwp_mupd`,
`Sig.mupd_glwp`).

## Main statements
`Sig.glwp_of_lwp`, `Sig.glwp_wand`, `Sig.glwp_mono`, `Sig.glwp_fupd`, `Sig.fupd_glwp`,
`Sig.glwp_mupd`, `Sig.mupd_glwp` -/

@[expose] public noncomputable section

namespace Lantana
namespace HeapLang.Sig
open Iris Iris.BI NoStepIndex Lantana.HeapLang

variable {S : Sig} {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} {i : ThreadId}
  {E : NSet Name} {e : Exp} {Φ Ψ : Val → S.iProp}

/-- The judgment at no hypothesis of coinduction is the judgment at any. -/
theorem glwp_of_lwp : S.lwpAt G i E e Φ ⊢ S.glwpAt G r g i E e Φ :=
  glwp_of_plwp_bot

/-- The postcondition is weakened by a wand. -/
theorem glwp_wand : S.glwpAt G r g i E e Φ ⊢ (∀ v, Φ v -∗ Ψ v) -∗ S.glwpAt G r g i E e Ψ :=
  wand_intro Lantana.glwp_wand

/-- The postcondition is weakened by an entailment. -/
theorem glwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : S.glwpAt G r g i E e Φ ⊢ S.glwpAt G r g i E e Ψ :=
  Lantana.glwp_mono h

/-- A masked update of `G` at the mask of the goal is taken off the postcondition. -/
theorem glwp_fupd :
    S.glwpAt G r g i E e (fun v => S.fupdAt G E E (Φ v)) ⊢ S.glwpAt G r g i E e Φ :=
  Lantana.glwp_fupd

/-- A masked update of `G` at the mask of the goal is taken off the judgment. -/
theorem fupd_glwp : S.fupdAt G E E (S.glwpAt G r g i E e Φ) ⊢ S.glwpAt G r g i E e Φ :=
  Lantana.fupd_glwp

/-- A model update of `G` at the mask of the goal is taken off the postcondition. -/
theorem glwp_mupd :
    S.glwpAt G r g i E e (fun v => S.mupdAt G E E (Φ v)) ⊢ S.glwpAt G r g i E e Φ :=
  Lantana.glwp_mupd

/-- A model update of `G` at the mask of the goal is taken off the judgment. -/
theorem mupd_glwp : S.mupdAt G E E (S.glwpAt G r g i E e Φ) ⊢ S.glwpAt G r g i E e Φ :=
  Lantana.mupd_glwp

end HeapLang.Sig
end Lantana

end

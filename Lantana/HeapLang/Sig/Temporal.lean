/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Basic
public import Lantana.HeapLang.TemporalLaws
public import Lantana.ProgramLogic.Formula.TemporalRules
public import Lantana.ProofMode.Temporal
public import Lantana.ProofMode.Guarantee

/-! # The temporal formulas of a signature

The words of a signature `S : Sig` for the trace layer: the guarantee at what is known
(`S.guar`, beside `S.guarAt G` of `Lantana/HeapLang/Sig/Basic.lean`), the canonical trace property
of a code (`S.canon`), and the temporal formulas over the codes of the signature: an always
registered with a chosen trace property (`S.alwaysIAs`), an always (`S.alwaysI`), an until
(`S.untilI`) with its persistent part (`S.untilIPers`), a finally (`S.finallyI`), and the
invariant over the state of an obligation (`S.oblInv`). Each is a
reducible abbreviation of the formula at the level of the signature
(`Lantana/ProgramLogic/Formula/Temporal.lean`), so that what the level states of it holds of the
word as it stands: its rules at every knowledge (`Level.alwaysI_alloc`, `Level.alwaysI_acc`,
`Level.untilI_alloc`, `Level.untilI_discharge`, `Level.guar_alwaysI`, …, in
`Lantana/ProgramLogic/Formula/TemporalRules.lean`), its code (`HasCode`), so that a formula stands
inside the code of another, its opening by `iinv` (`Lantana/ProofMode/Temporal.lean`), and the
inference of its guarantee (`Lantana/ProofMode/Guarantee.lean`). The trace properties are over the
configurations of HeapLang with no event; the heap assertions are their atoms
(`Lantana/HeapLang/TemporalLaws.lean`, imported here: without them the inference of a guarantee
takes a heap assertion for `⌜True⌝ₜ`).

## Main statements
`Sig.guar`, `Sig.canon`, `Sig.alwaysIAs`, `Sig.alwaysI`, `Sig.untilI`, `Sig.untilIPers`,
`Sig.finallyI`, `Sig.oblInv` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI NoStepIndex NoStepIndex.Formula Lantana.Model
open Lantana.HeapLang
open Ordinals (Ordinal)

namespace HeapLang.Sig
variable (S : Sig)

/-- The guarantee at what is known, of the level `s`: from `P`, the run satisfies `T`. -/
abbrev guar (s : Ordinal.{0}) (P : S.iProp) (T : TrProp (EventCfg Exp State Empty)) : S.iProp :=
  S.guarAt S.known s P T

/-- The canonical trace property of the code `p` at the level `s`: what its meaning guarantees at
every knowledge. -/
abbrev canon (s : Ordinal.{0}) (p : S.Code) : TrProp (EventCfg Exp State Empty) :=
  S.level.canon s p

/-- The always of the code `p` at the level `s`, in the namespace `N`, registered with the trace
property `T` in place of the canonical property of `p`. -/
abbrev alwaysIAs (s : Ordinal.{0}) (N : Namespace) (p : S.Code)
    (T : TrProp (EventCfg Exp State Empty)) : S.iProp :=
  S.level.alwaysIAs s N p T

/-- The always of the code `p` at the level `s`, in the namespace `N`. -/
abbrev alwaysI (s : Ordinal.{0}) (N : Namespace) (p : S.Code) : S.iProp :=
  S.level.alwaysI s N p

/-- The until on the obligation `k` at the level `s`, in the namespace `N`, with the share `q` of
the user's half of `k`: `p` until `p'`. -/
abbrev untilI (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p p' : S.Code) : S.iProp :=
  S.level.untilI s N k q p p'

/-- The persistent part of `S.untilI s N k q p p'`: what is left without the share. -/
abbrev untilIPers (s : Ordinal.{0}) (N : Namespace) (k : OblId) (p p' : S.Code) : S.iProp :=
  S.level.untilIPers s N k p p'

/-- The finally on the obligation `k`: eventually `p'`. -/
abbrev finallyI (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p' : S.Code) : S.iProp :=
  S.level.finallyI s N k q p'

/-- The invariant over the state of the obligation `k` in the namespace `N`: `p` while `k` is
assigned, `p'` once it is discharged. -/
abbrev oblInv (N : Namespace) (k : OblId) (p p' : S.Code) : S.iProp :=
  S.level.oblInv N k p p'

end HeapLang.Sig

end Lantana

end

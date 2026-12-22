/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.Standard
public import Lantana.ProgramLogic.Formula.Temporal
public import Lantana.HeapLang.Fairness
public import Lantana.HeapLang.State

/-! # The signature of a HeapLang user, and its words

A signature `S : Sig` is what a user of HeapLang chooses once: the fair choices of the program
(`S.Idx`), what they add to the core of the logic (first-order resources, a ghost constructor,
nodes and asks with their algebras and validities) and the rank of the formulas, at least `ω`.
The whole (`S.Base`, `S.GF`, `S.nodes`, `S.asks`, `S.level`, `S.theory`) is the standard core of
`Lantana/ProgramLogic/Formula/Standard.lean` at HeapLang: its asks hold HeapLang's live calls, its
base HeapLang's core (`HeapLang.Core`: the heap, the thread map, the cells of the model at the
fair choices and those of the trace layer) beside the user's resources. A user gets one from
`heapSig`; a library is stated at a variable `{S : Sig}` and asks what it needs by membership
(`[Component A S.Base]`, `[GhostIn F S.GF]`, …). The words a user writes (`S.iProp`, `S.Code`,
`S.Know`, `S.known`, `S.glwpAt`, `S.lwp`, …) abbreviate the level's and the theory's, so every
rule of the level applies to them as they are.

## Main statements
`HeapLang.Core`, `Sig`, `Sig.level`, `Sig.theory`, `Sig.glwpAt`, `Sig.lwp`, `Sig.Generated`,
`Sig.lProgramRank` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI ORA NoStepIndex NoStepIndex.Formula Lantana.Formula Lantana.Model
open Lantana.HeapLang
open Ordinals Ordinals.Ordinal

/-! ## The core of HeapLang -/

namespace HeapLang

/-- The fixed base of HeapLang at the fair choices `Idx`: the heap, the thread map, the cells of
the model and those of the trace layer. A definition, with one membership instance per algebra,
so that each is found in one step. -/
def Core (Idx : Type) : Type 2 :=
  HeapR Loc (Option Val) HeapF × ThreadMapR × ModelR Idx × TraceR Exp State Empty

variable {Idx : Type}

/-- Found in one step: the type of every proposition of a signature mentions it. -/
instance Core.instUCMRA : UCMRA (Core Idx) := by
  unfold Core; infer_instance

/-- The heap. -/
instance Core.heapLangIn : HeapLangIn (Core Idx) := by
  unfold Core; infer_instance

/-- The thread map. -/
instance Core.threadMapIn : ThreadMapIn (Core Idx) := by
  unfold Core; infer_instance

/-- The cells of the model. -/
instance Core.modelIn : ModelIn Idx (Core Idx) := by
  unfold Core; infer_instance

/-- The cells of the trace layer. -/
instance Core.traceIn : TraceIn Exp State Empty (Core Idx) := by
  unfold Core; infer_instance

end HeapLang

/-- The thread map of the core of a signature's base. -/
instance Standard.BaseOf.threadMapIn {Core : Type 2} [UCMRA Core] {Res : Type 2} [UCMRA Res]
    [ThreadMapIn Core] : ThreadMapIn (Standard.BaseOf Core Res) :=
  { toComponent := Standard.BaseOf.componentCore }

/-! ## The signature -/

/-- The signature of a HeapLang user: the fair choices of the program, their first-order
resources, ghost constructor, nodes and asks beside the standard ones, with the algebras of the
nodes and the validities of the asks, and the rank of the formulas, at least `ω`. The resources
are in `Type 2`, the universe of the base; `heapSig` takes them by universe with no lift. -/
structure HeapLang.Sig where
  /-- The indices of the fair choices of the program. -/
  Idx : Type
  /-- The fair choices. -/
  [fairChoices : FairChoices Idx]
  /-- The first-order resources beside the core. -/
  ExtRes : Type 2
  /-- Their algebra. -/
  [instUCMRAExtRes : UCMRA ExtRes]
  /-- The ghost constructor beside the standard one. -/
  ExtGF : Type 3 → Type 3
  /-- Its algebra. -/
  [instUCMRAExtGF : ∀ X, UCMRA (ExtGF X)]
  /-- The nodes beside the standard ones. -/
  extNodes : Signature.{3}
  /-- The asks beside the standard ones. -/
  extAsks : Signature.{3}
  /-- The rank of the formulas. -/
  rank : Ordinal.{2}
  /-- The rank is at least `ω`: every finite rank, so every finite nesting of codes, is below the
  bound. -/
  [omega_le : RankLe ω rank]
  /-- The algebras of the nodes beside the standard ones. -/
  extAlgebras : Algebras (Standard.nodesOf extNodes) (Standard.asksOf Exp Val extAsks)
    (Standard.BaseOf (HeapLang.Core Idx) ExtRes) (Standard.GFOf Exp Val extNodes extAsks ExtGF) rank
    extNodes
  /-- The validities of the asks beside the standard ones. -/
  extValidities : Validities
    (Standard.levelOf Exp Val (HeapLang.Core Idx) ExtRes ExtGF extNodes extAsks rank extAlgebras)
    extAsks
  /-- They preserve fitting. -/
  [extValidities_preservesFits : extValidities.PreservesFitsAll]

attribute [instance] Sig.fairChoices Sig.instUCMRAExtRes Sig.instUCMRAExtGF Sig.omega_le
  Sig.extValidities_preservesFits

namespace HeapLang.Sig
variable (S : Sig)

/-! ## The whole of a signature -/

/-- The nodes: the standard ones and the user's. -/
abbrev nodes : Signature.{3} := Standard.nodesOf S.extNodes

/-- The asks: the standard ones, with HeapLang's live calls, and the user's. -/
abbrev asks : Signature.{3} := Standard.asksOf Exp Val S.extAsks

/-- The base: HeapLang's core and the user's first-order resources. -/
abbrev Base : Type 2 := Standard.BaseOf (HeapLang.Core S.Idx) S.ExtRes

/-- The ghost constructor: the standard one and the user's. -/
abbrev GF : Type 3 → Type 3 := Standard.GFOf Exp Val S.extNodes S.extAsks S.ExtGF

/-- The level of the rank of the signature. -/
abbrev level : Level S.nodes S.asks S.Base S.GF S.rank :=
  Standard.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
    S.extAlgebras

/-- The theory. -/
abbrev theory : Theory S.level :=
  Standard.theoryOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
    S.extAlgebras S.extValidities

/-! ## The words -/

/-- The propositions. -/
abbrev iProp : Type 3 := Lantana.iProp S.Base S.GF

/-- The claims: those of the level. -/
abbrev Claim : Type 3 := S.level.Claim

/-- The knowledges: those of the level, a proposition at each claim. -/
abbrev Know : Type 3 := S.level.Know

/-- The codes. -/
abbrev Code : Type 3 := NoStepIndex.Formula.Code S.level

/-- The bound, `.rank (Rank.succ S.rank)`: it contains the rank of the signature, so `ω` and
every finite rank. -/
abbrev bound : Bound Ordinal.{2} := S.level.bound

/-- What is known: the one knowledge of the theory. -/
abbrev known : S.Know := S.theory.known

/-- The knowledge `G` is generated by the theory: what is known, or a knowledge at which an
introduction rule asks a claim to be valid. What is known is in each, so a specification that
brings a known claim to its knowledge asks `[S.Generated G]`. -/
class Generated (G : S.Know) : Prop where
  /-- The knowledge is generated by the validity of the theory. -/
  generated : S.theory.Generated G

/-- No index on the knowledge: at a signature written out, as `heapSig`, what is known reduces to
its fields, which an index taken at a variable signature would not match. -/
instance generated_known : S.Generated (no_index S.known) :=
  ⟨S.theory.generated_known⟩

/-- The masked update at the knowledge `G`: that of the level. -/
abbrev fupdAt (G : S.Know) (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.level.fupdAt G E₁ E₂ P

/-- The masked update at what is known. -/
abbrev fupd (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.fupdAt S.known E₁ E₂ P

/-- The model update at the knowledge `G`, under the bound of the signature. -/
abbrev mupdAt (G : S.Know) (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.level.mupdAt G E₁ E₂ P

/-- The model update at what is known. -/
abbrev mupd (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.mupdAt S.known E₁ E₂ P

/-- The calls at the knowledge `G`: the runs of the live call claims that `G` holds, the licence
of `G`. The weakest precondition at `G` is against them. -/
abbrev callsAt (G : S.Know) : LCallSpec S.Base S.GF Exp Val :=
  callsRelative S.level ∅ G

/-- The weakest precondition of the thread `i` at the knowledge `G`, with the coinduction
hypotheses `r`, usable at once, and `g`, usable after a step. It is against `S.callsAt G`, so the
claims of `G` run: it is relative to `G`. At a `G` that is only generated it does not close; at
`S.known` it does, through `Theory.plwp_close`. The judgment against no call is
`Theory.lwpAt S.theory G`. -/
abbrev glwpAt (G : S.Know) (r g : LConf S.Base S.GF Exp Val → S.iProp) (i : ThreadId)
    (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.level.glwpAt G (S.callsAt G) r g i E e Φ

/-- The weakest precondition of the thread `i` at the knowledge `G`, at no hypothesis of
coinduction. -/
abbrev lwpAt (G : S.Know) (i : ThreadId) (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) :
    S.iProp :=
  S.glwpAt G noHyp noHyp i E e Φ

/-- The weakest precondition of the thread `i` at what is known, where the known claims run (it
is not `Theory.lwp S.theory`, the judgment against no call). -/
abbrev lwp (i : ThreadId) (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.lwpAt S.known i E e Φ

/-- The guarantee at the knowledge `G` of the level `s`: from `P`, the run satisfies `T`. -/
abbrev guarAt (G : S.Know) (s : Ordinal.{0}) (P : S.iProp)
    (T : TrProp (EventCfg Exp State Empty)) : S.iProp :=
  S.level.guarAt G s P T

/-- HeapLang's program parameters fit at the rank of the bound, which the fitting of the weakest
precondition asks (`fits_plwp`). -/
theorem lProgramRank : LProgramRank S.Base S.GF Exp State Empty Val (Rank.succ S.rank) :=
  heapLangLProgramRank.mono (Rank.zero_le _)

end HeapLang.Sig

end Lantana

end

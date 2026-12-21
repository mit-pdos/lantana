/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.Standard
public import Lantana.ProgramLogic.Formula.Temporal
public import Lantana.ToyMach.BaseLemmas

/-! # The signature of a ToyMach user, and its words

A signature `S : ToyMach.Sig` is what a user of ToyMach chooses once: what they add to the core
of the logic (first-order resources, a ghost constructor, nodes and asks with their algebras and
validities) and the rank of the formulas, at least `ω`. The toy's fair choices are fixed
(`ToyMach.Idx`). The whole (`S.Base`, `S.GF`, `S.nodes`, `S.asks`, `S.level`, `S.theory`) is the
standard core of `Lantana/ProgramLogic/Formula/Standard.lean` at ToyMach: its asks hold the toy's
live calls, its base the toy's core (`ToyMach.Core`: the toy's ghost state, the cells of the
model at the toy's fair choices and those of the trace layer) beside the user's resources. A user
gets one from `toySig`; a development is stated at a variable `{S : ToyMach.Sig}` and asks what
it needs by membership. The words (`S.iProp`, `S.Code`, `S.Know`, `S.fupdAt`, `S.guarAt`, …) and
the toy's judgments at a knowledge (`S.wpHartAt G`, `S.wpDevAt G`, `S.wpPower G`, …) abbreviate
the level's and the toy's at the bound, the decoder and the calls of the knowledge, so every rule
of the level and of the toy applies to them as they are.

## Main statements
`ToyMach.Core`, `ToyMach.Sig`, `Sig.level`, `Sig.theory`, `Sig.wpThreadAt`, `Sig.wpHartAt`,
`Sig.wpHart`, `Sig.wpDevAt`, `Sig.wpDev`, `Sig.wpPower`, `Sig.lProgramRank`, `toySig` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI ORA NoStepIndex NoStepIndex.Formula Lantana.Formula Lantana.Model
open Ordinals Ordinals.Ordinal

/-! ## The core of ToyMach -/

namespace ToyMach

/-- The fixed base of ToyMach: the toy's ghost state, the cells of the model at the toy's fair
choices and those of the trace layer. A definition, with one membership instance per algebra, so
that each is found in one step. -/
def Core : Type 2 := ToyR × ModelR Idx × TraceR Expr State Event

/-- Found in one step: the type of every proposition of a signature mentions it. -/
instance Core.instUCMRA : UCMRA Core := by
  unfold Core; infer_instance

/-- The toy's ghost state. -/
instance Core.toyIn : ToyIn Core := by
  unfold Core; infer_instance

/-- The cells of the model. -/
instance Core.modelIn : ModelIn Idx Core := by
  unfold Core; infer_instance

/-- The cells of the trace layer. -/
instance Core.traceIn : TraceIn Expr State Event Core := by
  unfold Core; infer_instance

end ToyMach

/-- The toy's ghost state in the core of a signature's base. -/
instance Sig.BaseOf.toyIn {Core : Type 2} [UCMRA Core] {Res : Type 2} [UCMRA Res]
    [ToyMach.ToyIn Core] : ToyMach.ToyIn (Sig.BaseOf Core Res) :=
  { toComponent := Sig.BaseOf.componentCore }

namespace ToyMach
open Lantana.Sig (BaseOf ResOf nodesOf asksOf GFOf levelOf theoryOf)

/-! ## The signature -/

/-- The signature of a ToyMach user: their first-order resources, ghost constructor, nodes and
asks beside the standard ones, with the algebras of the nodes and the validities of the asks, and
the rank of the formulas, at least `ω`. The resources are in `Type 2`, the universe of the base;
`toySig` takes them by universe with no lift. -/
structure Sig where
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
  extAlgebras : Algebras (nodesOf extNodes) (asksOf Expr Val extAsks) (BaseOf Core ExtRes)
    (GFOf Expr Val extNodes extAsks ExtGF) rank extNodes
  /-- The validities of the asks beside the standard ones. -/
  extValidities : Validities
    (levelOf Expr Val Core ExtRes ExtGF extNodes extAsks rank extAlgebras) extAsks
  /-- They preserve fitting. -/
  [extValidities_preservesFits : extValidities.PreservesFitsAll]

attribute [instance] Sig.instUCMRAExtRes Sig.instUCMRAExtGF Sig.omega_le
  Sig.extValidities_preservesFits

namespace Sig
variable (S : Sig)

/-! ## The whole of a signature -/

/-- The nodes: the standard ones and the user's. -/
abbrev nodes : Signature.{3} := nodesOf S.extNodes

/-- The asks: the standard ones, with the toy's live calls, and the user's. -/
abbrev asks : Signature.{3} := asksOf Expr Val S.extAsks

/-- The base: the toy's core and the user's first-order resources. -/
abbrev Base : Type 2 := BaseOf Core S.ExtRes

/-- The ghost constructor: the standard one and the user's. -/
abbrev GF : Type 3 → Type 3 := GFOf Expr Val S.extNodes S.extAsks S.ExtGF

/-- The level of the rank of the signature. -/
abbrev level : Level S.nodes S.asks S.Base S.GF S.rank :=
  levelOf Expr Val Core S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank S.extAlgebras

/-- The theory. -/
abbrev theory : Theory S.level :=
  theoryOf Expr Val Core S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank S.extAlgebras
    S.extValidities

/-! ## The words -/

/-- The propositions. -/
abbrev iProp : Type 3 := Lantana.iProp S.Base S.GF

/-- The knowledges: those of the level, a proposition at each claim. -/
abbrev Know : Type 3 := S.level.Know

/-- The codes. -/
abbrev Code : Type 3 := NoStepIndex.Formula.Code S.level

/-- The bound, `.rank (Rank.succ S.rank)`: it contains the rank of the signature, so `ω` and
every finite rank. -/
abbrev bound : Bound Ordinal.{2} := S.level.bound

/-- What is known: the one knowledge of the theory. -/
abbrev known : S.Know := S.theory.known

/-- The masked update at the knowledge `G`: that of the level. -/
abbrev fupdAt (G : S.Know) (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.level.fupdAt G E₁ E₂ P

/-- The model update at the knowledge `G`, under the bound of the signature. -/
abbrev mupdAt (G : S.Know) (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.level.mupdAt G E₁ E₂ P

/-- The calls at the knowledge `G`: the runs of the live call claims that `G` holds, the licence
of `G`. The toy's judgments at `G` are against them. -/
abbrev callsAt (G : S.Know) : LCallSpec S.Base S.GF Expr Val :=
  callsRelative S.level ∅ G

/-- The guarantee at the knowledge `G` of the level `s`: from `P`, the run satisfies `T`. -/
abbrev guarAt (G : S.Know) (s : Ordinal.{0}) (P : S.iProp)
    (T : TrProp (EventCfg Expr State Event)) : S.iProp :=
  S.level.guarAt G s P T

/-- The toy's program parameters fit at the rank of the bound, which the fitting of the weakest
precondition asks (`fits_plwp`). -/
theorem lProgramRank : LProgramRank S.Base S.GF Expr State Event Val (Rank.succ S.rank) :=
  toyLProgramRank.mono (Rank.zero_le _)

/-! ## The toy's judgments at a knowledge

Each is the toy's judgment of `Lantana/ToyMach/BaseLemmas.lean` at the bound of the signature,
the decoder of the knowledge `G` and the calls of `G`. -/

/-- Thread `i` at `e` in era `g`, at the knowledge `G`. -/
abbrev wpThreadAt (G : S.Know) (γs : EraNames) (g : Nat) (own : Idx → Prop) (i : ThreadId)
    (c : Idx → Nat) (D : OblIds) (e : Expr) (rh : LConf S.Base S.GF Expr Val → S.iProp := noHyp)
    (gh : LConf S.Base S.GF Expr Val → S.iProp := noHyp) : S.iProp :=
  ToyMach.wpThreadAt S.bound (S.level.dec G) (S.callsAt G) γs g own i c D e rh gh

/-- Hart `h` of era `g` at thread `i`, at the knowledge `G`. -/
abbrev wpHartAt (G : S.Know) (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId)
    (c : Idx → Nat) (D : OblIds) (m : Prog) (rh : LConf S.Base S.GF Expr Val → S.iProp := noHyp)
    (gh : LConf S.Base S.GF Expr Val → S.iProp := noHyp) : S.iProp :=
  ToyMach.wpHartAt S.bound (S.level.dec G) (S.callsAt G) γs g h i c D m rh gh

/-- Hart `h` of era `g` at every thread id and counts, at the knowledge `G`. -/
abbrev wpHart (G : S.Know) (γs : EraNames) (g : Nat) (h : HartId) (m : Prog)
    (rh : LConf S.Base S.GF Expr Val → S.iProp := noHyp)
    (gh : LConf S.Base S.GF Expr Val → S.iProp := noHyp) : S.iProp :=
  ToyMach.wpHart S.bound (S.level.dec G) (S.callsAt G) γs g h m rh gh

/-- The device of era `g` at thread `i`, at the knowledge `G`. -/
abbrev wpDevAt (G : S.Know) (γs : EraNames) (g : Nat) (i : ThreadId) (c : Idx → Nat)
    (D : OblIds) (m : DevProg) (rh : LConf S.Base S.GF Expr Val → S.iProp := noHyp)
    (gh : LConf S.Base S.GF Expr Val → S.iProp := noHyp) : S.iProp :=
  ToyMach.wpDevAt S.bound (S.level.dec G) (S.callsAt G) γs g i c D m rh gh

/-- The device of era `g` at every thread id and counts, at the knowledge `G`. -/
abbrev wpDev (G : S.Know) (γs : EraNames) (g : Nat) (m : DevProg)
    (rh : LConf S.Base S.GF Expr Val → S.iProp := noHyp)
    (gh : LConf S.Base S.GF Expr Val → S.iProp := noHyp) : S.iProp :=
  ToyMach.wpDev S.bound (S.level.dec G) (S.callsAt G) γs g m rh gh

/-- The power thread at thread `i`, at the knowledge `G`. -/
abbrev wpPower (G : S.Know) (i : ThreadId) (rh : LConf S.Base S.GF Expr Val → S.iProp := noHyp)
    (gh : LConf S.Base S.GF Expr Val → S.iProp := noHyp) : S.iProp :=
  ToyMach.wpPower S.bound (S.level.dec G) (S.callsAt G) i rh gh

end Sig

/-! ## The standard signature -/

/-- The standard signature with the user's first-order resources (by universe), ghost
constructor, nodes, asks and rank, by default nothing and `ω`: the algebras of the nodes and the
validities of the asks are those their libraries declare (`AlgebrasFor`, `ValiditiesFor`), found
by instance search. Resources over layers or measures, in `Type 1`, go to `ExtRes₁`, and
resources over fuel, in `Type 2`, to `ExtRes₂`, with no lift. -/
abbrev toySig (ExtRes : Type := Unit) [UCMRA ExtRes] (ExtRes₁ : Type 1 := ULift Unit)
    [UCMRA ExtRes₁] (ExtRes₂ : Type 2 := ULift Unit) [UCMRA ExtRes₂]
    (ExtGF : Type 3 → Type 3 := fun _ => ULift Unit) [∀ X, UCMRA (ExtGF X)]
    (extNodes : Signature.{3} := Signature.none) (extAsks : Signature.{3} := Signature.none)
    (rank : Ordinal.{2} := ω) [RankLe ω rank]
    {extAlgebras : Algebras (nodesOf extNodes) (asksOf Expr Val extAsks)
      (BaseOf Core (ResOf ExtRes ExtRes₁ ExtRes₂)) (GFOf Expr Val extNodes extAsks ExtGF) rank
      extNodes}
    [AlgebrasFor extNodes (nodesOf extNodes) (asksOf Expr Val extAsks)
      (BaseOf Core (ResOf ExtRes ExtRes₁ ExtRes₂)) (GFOf Expr Val extNodes extAsks ExtGF) rank
      extAlgebras]
    {extValidities : Validities (levelOf Expr Val Core (ResOf ExtRes ExtRes₁ ExtRes₂) ExtGF
      extNodes extAsks rank extAlgebras) extAsks}
    [ValiditiesFor extAsks (levelOf Expr Val Core (ResOf ExtRes ExtRes₁ ExtRes₂) ExtGF extNodes
      extAsks rank extAlgebras) extValidities]
    [extValidities.PreservesFitsAll] :
    Sig :=
  ⟨ResOf ExtRes ExtRes₁ ExtRes₂, ExtGF, extNodes, extAsks, rank, extAlgebras, extValidities⟩

end ToyMach

end Lantana

end

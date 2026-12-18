module

public import NoStepIndex.Model.Formula.Reading
public import NoStepIndex.Model.Inv.ProofMode

/-! # The proof mode of the invariant of a code

Iris-Lean's tactic `iinv` opens the handle of the invariant of a code, `p.handle N`
(`Model/Formula/Invariants.lean`), as it opens an invariant of Iris: the body it gives is the
reading of the code at the knowledge of the goal, the proposition a user writes (`Code.Reads`,
`Model/Formula/Reading.lean`), and not the decoder's reading of the label of the formula.

The accessor is `Code.handle_acc` at the knowledge `G` of the goal: from the mask `E`, a masked
update to `E \ N` under the bound of the level at the decoder at `G`, that gives the reading `P G`
and takes it back (`intoAcc_handle`); the side condition is `N ⊆ E`, which `solve_ndisj` closes.
The masked update and the weakest precondition at an atomic expression eliminate it
(`Model/Inv/ProofMode.lean`, `ProgramLogic/WeakestPre/`), and fix `G` and `E`.

The accessor is found by a tactic of the proof mode's instance search (`intoAccHandle`), not by
an instance: a code is an abbreviation, so instance search, which indexes a goal up to reducible
definitions, sees the handle of a code as `invAt N r x` at the formula `x` of the code, where the
code and its reading are gone, and finds the accessor of the label (`intoAcc_invAt`), whose body
is the decoder's reading. The tactic reads the hypothesis as it is written, finds the handle of a
code in it, and gives the accessor of the reading; at any other invariant it gives way to the
instances. The namespace of a handle `p.handle ↑N` is found by `iinv N with …` through the
instance of `invAt` (`intoInv_invAt`).

## Main statements
`intoAcc_handle`, `intoAccHandle` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Iris.ProofMode ORA

universe u v

section Handle
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}
  {L : Level S A B GF r}

/-- The handle of the invariant of the code `p` in `N` is an accessor from the mask `E` to
`E \ N` under the bound of the level at the decoder at the knowledge `G`, whose body is the
reading `P G` of `p` (`Code.handle_acc`). -/
theorem intoAcc_handle (p : Code L) {P : (Claim S A (Carrier B GF r) → IProp I B GF) →
    IProp I B GF} [h : p.Reads P] (N : NSet Name) {E : NSet Name}
    {G : Claim S A (Carrier B GF r) → IProp I B GF} :
    IntoAcc (X := Unit) (p.handle N) (N ⊆ E) iprop(True)
      (fupd L.bound (L.dec G) E (E \ N)) (fupd L.bound (L.dec G) (E \ N) E)
      (fun _ => P G) (fun _ => P G) (fun _ => none) where
  into_acc hNE := by
    dsimp only [accessor, Option.getD]
    rw [← h.pred_eq]
    iintro #Hinv -
    imod p.handle_acc G hNE $$ Hinv with ⟨HP, Hclose⟩
    imodintro
    iexists ()
    iframe HP
    iexact Hclose

end Handle

public meta section
open Lean Meta

/-- The code `p` and the set of names `N` of a handle `p.handle N` that the proposition `P` is,
up to the unfolding of the abbreviations at its head (`Sig.inv S N p`, a library's handle): the
first `Code.handle` met. -/
partial def handleOf? (P : Expr) : MetaM (Option (Expr × Expr)) := do
  let P ← instantiateMVars P
  if P.isAppOf ``Code.handle then
    let n := P.getAppNumArgs
    return some (P.getArg! (n - 2), P.getArg! (n - 1))
  let some P' ← withReducible <| unfoldDefinition? P | return none
  handleOf? P'.headBeta

/-- Iris-Lean's `IntoAcc` at the handle of the invariant of a code: the accessor of its reading
(`intoAcc_handle`), with the reading found by instance search (`Code.Reads`). At a proposition
that is not the handle of a code, the instances. -/
@[ipm_tactic_instance IntoAcc _ _ _ _ _ _ _ _]
def intoAccHandle : SynthTactic := fun e => do
  let_expr IntoAcc _ _ _ Pacc _ _ _ _ _ _ _ := e | return .continue
  let some _ ← handleOf? Pacc | return .continue
  let s ← saveState
  let lem ← mkConstWithFreshMVarLevels ``intoAcc_handle
  let (mvars, _, concl) ← forallMetaTelescope (← inferType lem)
  unless ← isDefEq concl e do
    s.restore
    return .continue
  for m in mvars do
    let m := m.mvarId!
    if !(← m.isAssigned) && (← m.getKind) matches .synthetic then
      let some inst ← synthInstance? (← instantiateMVars (← m.getType))
        | s.restore; return .continue
      m.assign inst
  return .success (← instantiateMVars (mkAppN lem mvars))

end

end Formula
end NoStepIndex

end

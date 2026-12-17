import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # A callback that stores itself, against an interface

One proof of a callback that stores itself in a cell and runs the previous occupant, by
consistent knowledge alone: no rank, no fitting, no model of the registry
(`docs/two-foundations.md` §3, `docs/consistent-knowledge.md` §2.3). The logic is any separation
logic with a registry of invariants and a heap.

A `Layout` gives a domain, a namespace, the label of the invariant of each cell and a decoder at
each knowledge; `Layout.Realizes` asks that the decoder at the label of a cell be its body,
`∃ t, l ↦ t ∗ □ G t`, at the generated knowledges only, and says nothing of how the equation
holds. `exchange l` is a task (`Realizes.exchange_isTask`) by coinduction for one claim, against an
arbitrary generated knowledge `G`: open the handle, exchange, close the invariant with the claim
being proved, and run the claim of the previous occupant through the licence of `G`. The proof
never learns what the previous occupant is. `demo` calls the callback, which runs `skip`, and then
the occupant, which is the callback again and loops: the weakest precondition is one of safety,
not of termination.

Main statements: `Realizes.exchange_isTask`, `Realizes.demo_closed`. -/

noncomputable section

namespace NoStepIndex
namespace Foundations.Callback
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- Where the cells of the callbacks live: names, labels and the decoder. -/
structure Layout (PROP Nm K : Type _) where
  /-- The domain of world satisfaction, and the mask of every claim. -/
  domain : NSet Nm
  /-- The namespace of the invariants of the cells. -/
  ns : NSet Nm
  /-- The label of the invariant of the cell `l`. -/
  label : Loc → K
  /-- The decoder at a knowledge `G`. -/
  dec : (Val → PROP) → K → PROP

/-- The callback of the cell `l`: it puts itself in the cell and calls the previous occupant. -/
def exchange (l : Loc) : Val := hl_val(rec self _ := xchg(#l, self) #())

/-- The callback that does nothing. -/
def skip : Val := hl_val(λ _, #())

/-- Allocate a cell holding `skip`, call the callback of the cell once, then call the occupant
of the cell. -/
def demo : Exp :=
  hl(let l := ref(v(&skip)); (rec self _ := xchg(l, self) #()) #(); (!l) #())

namespace Layout
variable {PROP Nm K : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP]
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)] (L : Layout PROP Nm K)

/-- The claims: a claim is a value `t`, about the call `t #()` over the domain, with the
postcondition `True`. (An `abbrev`, so that the proof mode sees the projections.) -/
abbrev tasks : Claims PROP Nm K Exp Val Val where
  dec := L.dec
  mask _ := L.domain
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

/-- A task: a claim that is known over the domain, with no ambient call specification. -/
abbrev isTask : Val → PROP := L.tasks.known L.domain ∅

/-- The handle of the cell `l`: the invariant of its label, in the namespace. -/
abbrev handle (l : Loc) : PROP := inv L.ns (L.label l)

/-- A closed weakest precondition over the domain: at the decoder at the tasks, against the empty
call specification, at no hypothesis. -/
abbrev closed (e : Exp) : PROP :=
  pwp L.domain (L.dec L.isTask) ∅ ⊥ L.domain e (fun _ => iprop(True))

/-- The body of the cell `l` at the knowledge `G`: it holds a value `t` and the persistent claim
`G t`. -/
abbrev body (G : Val → PROP) (l : Loc) : PROP := iprop(∃ t : Val, l ↦ t ∗ □ G t)

/-- The layout realizes the interface: room for the invariants of the cells, and the decoder at
the label of a cell is its body at every generated knowledge. Nothing is asked at any other
knowledge. -/
structure Realizes : Prop where
  /-- The namespace is in the domain. -/
  subset : NSet.Subset L.ns L.domain
  /-- Outside any finite list of names, the namespace has a name of the domain that admits the
  label of the cell `l`. -/
  fresh : ∀ l xs, ∃ k, k ∉ (xs : List Nm) ∧ L.domain k ∧ L.ns k ∧
    Registry.admits (PROP := PROP) k (L.label l)
  /-- At every generated knowledge the decoder at the label of a cell is its body. -/
  read : ∀ G, L.tasks.Generated L.domain ∅ G → ∀ l, L.dec G (L.label l) = body G l

variable {L} {l : Loc} {t : Val} (h : Realizes L)

theorem isTask_closed : L.isTask t ⊢ L.closed hl(v(&t) #()) := Claims.known_plain

namespace Realizes
include h

theorem access {G : Val → PROP} (hG : L.tasks.Generated L.domain ∅ G) :
    L.handle l ⊢ fupd L.domain (L.dec G) L.domain (NSet.diff L.domain L.ns)
      iprop(body G l ∗
        (body G l -∗ fupd L.domain (L.dec G) (NSet.diff L.domain L.ns) L.domain emp)) :=
  h.read G hG l ▸ inv_acc (c := L.label l) h.subset h.subset

theorem allocate :
    body L.isTask l ⊢ fupd L.domain (L.dec L.isTask) L.domain L.domain (L.handle l) :=
  h.read _ Claims.generated_known l ▸ inv_alloc (c := L.label l) (h.fresh l)

theorem run_cell : L.handle l ⊢ L.closed hl((!#l) #()) := by
  iintro #H
  hl_bind
  imod h.access Claims.generated_known $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  iapply isTask_closed
  iexact Hv

/-- The callback is a task, from the handle of its cell, by coinduction for one claim: the
invariant is closed with the claim being proved, and the previous occupant, which may be the same
callback, runs through the licence of the same arbitrary generated knowledge. -/
theorem exchange_isTask : L.handle l ⊢ L.isTask (exchange l) := by
  refine L.tasks.known_cofix_pure_step (e' := hl(xchg(#l, v(&(exchange l))) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G hG hself => ?_
  iintro #H
  hl_bind
  imod h.access hG $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_xchg $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists exchange l
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply hself
      iexact H
  imodintro
  iapply L.tasks.gwp_run_post (G := G) (c := v) CallSpec.le_union_left (NSet.Subset.refl _) rfl
  iexact Hv

theorem exchange_closed : L.handle l ⊢ L.closed hl(v(&(exchange l)) #()) :=
  h.exchange_isTask.trans isTask_closed

omit h in
theorem skip_isTask : ⊢ L.isTask skip :=
  L.tasks.known_intro_pure_step (e' := hl(#()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun _ _ => true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

/-- The program is safe, as a closed weakest precondition over the domain. -/
theorem demo_closed : ⊢ L.closed demo := by
  unfold demo
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pure
  hl_pure
  imod h.allocate (l := l) $$ [Hl] with #H
  · iexists skip
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iapply skip_isTask (L := L)
  iapply pwp_seq
  hl_pure
  rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
  iapply gwp_wand
  isplitl []
  · iapply h.exchange_closed
    iexact H
  iintro %v -
  iapply h.run_cell
  iexact H

end Realizes
end Layout
end Foundations.Callback
end NoStepIndex

end

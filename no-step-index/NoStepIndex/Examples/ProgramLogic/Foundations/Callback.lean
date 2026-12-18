module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # A callback that stores itself, against an interface

One proof of a callback that stores itself in a heap cell and runs the previous occupant, by
consistent knowledge alone: no rank, no fitting, no model of the registry
(`docs/two-foundations.md` §3, `docs/consistent-knowledge.md` §2.3). The logic is any separation
logic with a registry of invariants and a heap.

A `Layout` gives a domain (a set of cells of the registry), a namespace (a set of names), the
label of the invariant of each heap cell and a decoder at each knowledge. The claims and the
closed weakest preconditions are at the full mask. `Layout.Realizes` asks room in the domain for
the invariants of the heap cells, and that the decoder at the label of a heap cell be its body,
`∃ t, l ↦ t ∗ □ G t`, at the generated knowledges only; it says nothing of how the equation
holds. `exchange l` is a task (`Realizes.exchange_isTask`) by coinduction for one claim, against an
arbitrary generated knowledge `G`: open the handle, exchange, close the invariant with the claim
being proved, and run the claim of the previous occupant through the licence of `G`. The proof
never learns what the previous occupant is. `demo` calls the callback, which runs `skip`, and then
the occupant, which is the callback again and loops: the weakest precondition is one of safety,
not of termination.

Main statements: `Realizes.exchange_isTask`, `Realizes.demo_closed`. -/

@[expose] public section

namespace NoStepIndex
namespace Foundations.Callback
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- Where the heap cells of the callbacks are registered: a domain, a namespace, labels and the
decoder. -/
structure Layout (PROP Ce Nm K : Type _) where
  /-- The domain of world satisfaction: the cells of the registry it owns. -/
  domain : NSet Ce
  /-- The namespace of the invariants of the heap cells. -/
  nspace : NSet Nm
  /-- The label of the invariant of the heap cell `l`. -/
  label : Loc → K
  /-- The decoder at a knowledge `G`. -/
  dec : (Val → PROP) → K → PROP

/-- The callback of the heap cell `l`: it puts itself in the cell and calls the previous
occupant. -/
def exchange (l : Loc) : Val := hl_val(rec self _ := xchg(#l, self) #())

/-- The callback that does nothing. -/
def skip : Val := hl_val(λ _, #())

/-- Allocate a heap cell holding `skip`, call the callback of the heap cell once, then call the
occupant of the heap cell. -/
def demo : Exp :=
  hl(let l := ref(v(&skip)); (rec self _ := xchg(l, self) #()) #(); (!l) #())

namespace Layout
variable {PROP Ce Nm K : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP]
  [Registry PROP Ce Nm K] [HeapG PROP Loc (Option Val)] (L : Layout PROP Ce Nm K)

/-- The claims: a claim is a value `t`, about the call `t #()` at the full mask, with the
postcondition `True`. (An `abbrev`, so that the proof mode sees the projections.) -/
abbrev tasks : Claims PROP Nm K Exp Val Val where
  dec := L.dec
  mask _ := NSet.univ
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

/-- A task: a claim that is known over the domain, with no ambient call specification. -/
abbrev isTask : Val → PROP := L.tasks.known L.domain ∅

/-- The handle of the heap cell `l`: the invariant of its label, in the namespace. -/
abbrev handle (l : Loc) : PROP := inv L.nspace (L.label l)

/-- A closed weakest precondition over the domain: at the decoder at the tasks, against the empty
call specification, at no hypothesis, at the full mask. -/
abbrev closed (e : Exp) : PROP :=
  pwp L.domain (L.dec L.isTask) ∅ ⊥ NSet.univ e (fun _ => iprop(True))

/-- The body of the heap cell `l` at the knowledge `G`: it holds a value `t` and the persistent
claim `G t`. -/
abbrev body (G : Val → PROP) (l : Loc) : PROP := iprop(∃ t : Val, l ↦ t ∗ □ G t)

/-- The layout realizes the interface: room in the domain for the invariants of the heap cells,
and the decoder at the label of a heap cell is its body at every generated knowledge. Nothing is
asked at any other knowledge. -/
structure Realizes : Prop where
  /-- The cells that admit the label of the heap cell `l` are cells of the domain. -/
  mem_domain : ∀ l k, Registry.admits (PROP := PROP) k (L.label l) → k ∈ L.domain
  /-- Outside any finite list of cells, the domain has a cell with a name in the namespace that
  admits the label of the heap cell `l`. -/
  fresh : ∀ l, PredInfinite fun k => k ∈ L.domain ∧ Registry.name (PROP := PROP) k ∈ L.nspace ∧
    Registry.admits (PROP := PROP) k (L.label l)
  /-- At every generated knowledge the decoder at the label of a heap cell is its body. -/
  read : ∀ G, L.tasks.Generated L.domain ∅ G → ∀ l, L.dec G (L.label l) = body G l

variable {L} {l : Loc} {t : Val} (h : Realizes L)

theorem isTask_closed : L.isTask t ⊢ L.closed hl(v(&t) #()) := Claims.known_plain

namespace Realizes
include h

theorem access {G : Val → PROP} (hG : L.tasks.Generated L.domain ∅ G) :
    L.handle l ⊢ fupd L.domain (L.dec G) NSet.univ (NSet.univ \ L.nspace)
      iprop(body G l ∗
        (body G l -∗ fupd L.domain (L.dec G) (NSet.univ \ L.nspace) NSet.univ emp)) :=
  h.read G hG l ▸ inv_acc (h.mem_domain l) (NSet.subset_univ _)

theorem allocate :
    body L.isTask l ⊢ fupd L.domain (L.dec L.isTask) NSet.univ NSet.univ (L.handle l) :=
  h.read _ Claims.generated_known l ▸ inv_alloc (h.fresh l)

theorem run_cell : L.handle l ⊢ L.closed hl((!#l) #()) := by
  iintro #H
  hl_bind
  imod h.access Claims.generated_known $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    iframe Hl Hv
  imodintro
  iapply isTask_closed $$ Hv

/-- The callback is a task, from the handle of its heap cell, by coinduction for one claim: the
invariant is closed with the claim being proved, and the previous occupant, which may be the same
callback, runs through the licence of the same arbitrary generated knowledge. -/
theorem exchange_isTask : L.handle l ⊢ L.isTask (exchange l) := by
  refine L.tasks.known_cofix_pure_step (e' := hl(xchg(#l, v(&(exchange l))) #()))
    purePrimStep_beta fun G hG hself => ?_
  iintro #H
  hl_bind
  imod h.access hG $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_xchg $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists exchange l
    iframe Hl
    imodintro
    iapply hself $$ H
  imodintro
  iapply L.tasks.gwp_run_post (c := v) CallSpec.le_union_left subset_refl rfl $$ Hv

theorem exchange_closed : L.handle l ⊢ L.closed hl(v(&(exchange l)) #()) :=
  h.exchange_isTask.trans isTask_closed

omit h in
theorem skip_isTask : ⊢ L.isTask skip :=
  L.tasks.known_intro_pure_step
    purePrimStep_beta
    fun _ _ => true_intro.trans (gwp_value (Φ := fun _ => iprop(True)))

/-- The program is safe, as a closed weakest precondition over the domain, at the full mask. -/
theorem demo_closed : ⊢ L.closed demo := by
  unfold demo
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pure
  hl_pure
  imod h.allocate $$ [Hl] with #H
  · iexists skip
    iframe Hl
    imodintro
    iapply skip_isTask
  iapply pwp_seq
  hl_pure
  rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
  iapply gwp_wand
  isplitl []
  · iapply h.exchange_closed $$ H
  iintro %v -
  iapply h.run_cell $$ H

end Realizes
end Layout
end Foundations.Callback
end NoStepIndex

end

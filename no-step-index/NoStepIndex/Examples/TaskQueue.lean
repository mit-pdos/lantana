import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.Adequacy

/-! # A task queue (header to be written) -/

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

/-! ## Programs -/

/-- The spin lock's acquire: exchange `#true` in until `#false` comes out. -/
def acquireV : Val := hl_val(rec loop l := if xchg(l, #true) then loop l else #())

/-- The spin lock's release. -/
def releaseV : Val := hl_val(λ l, l ← #false)

/-- Put the task `t` into the queue `q = (lock, cell)`: push it on the list in the cell. -/
def putV : Val :=
  hl_val(λ q t, v(&acquireV) (fst(q)); snd(q) ← injr((t, !snd(q))); v(&releaseV) (fst(q)))

/-- Take a task out of the queue: `injl #()` if it is empty, `injr t` for its first task `t`. -/
def takeV : Val :=
  hl_val(λ q, v(&acquireV) (fst(q));
    match !snd(q) with
    | injl(_) => v(&releaseV) (fst(q)); injl(#())
    | injr(p) => snd(q) ← snd(p); v(&releaseV) (fst(q)); injr(fst(p)))

/-- Run one task of the queue, if there is one: a task `t = (f, a)` is run as `f a`. -/
def runTaskV : Val :=
  hl_val(λ q, match v(&takeV) q with
    | injl(_) => #()
    | injr(t) => (fst(t)) (snd(t)))

/-- The worker: run the tasks of the queue, for ever. -/
def workerV : Val := hl_val(rec loop q := v(&runTaskV) q; loop q)

/-- Create a queue (an unlocked lock and an empty list) and fork a worker on it. -/
def initV : Val :=
  hl_val(λ _, let q := (ref(#false), ref(injl(#()))); fork(v(&workerV) q); q)

/-- The value of a list of tasks: `injl #()` for the empty list, `injr (t, ts)` for `t :: ts`. -/
def listVal : List Val → Val
  | [] => hl_val(injl(#()))
  | t :: ts => hl_val(injr((&t, &(listVal ts))))

/-- The value of the empty list. -/
theorem listVal_nil : listVal [] = hl_val(injl(#())) := rfl

/-- The value of a nonempty list. -/
theorem listVal_cons (t : Val) (ts : List Val) :
    listVal (t :: ts) = hl_val(injr((&t, &(listVal ts)))) := rfl

/-! ## The setting -/

/-- The base algebra: the heap, and no further ghost state. -/
abbrev QBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions: the tower at the rank type `I` over the heap, with the application labels
`U` (any: the invariants of this file are native). -/
abbrev QProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I QBase U

variable {I : Type} [Rank I] {U : Type → Type}

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type) [Rank I] (U : Type → Type) : Type :=
  NSet (IName I) × Exp × (Val → QProp I U)

section Defs

variable (S : NSet (IName I)) (D : (r : I) → U (Carrier QBase U r) → QProp I U) (r : I)

/-- The permission to put tasks of the class `J` into the queue `q`: for every task `(f, a)` and
resource `P` in `J`, `put q (f, a)` is safe from `P`. -/
abbrev PutSpec (q : Val) (J : Val → Val → QProp I U → Prop) : QProp I U :=
  iprop(□ ∀ (f a : Val) (P : QProp I U), ⌜J f a P⌝ -∗ P -∗
    wp S (dec D) S hl(v(&putV) v(&q) v((&f, &a))) (fun _ => iprop(True)))

/-- The coinduction hypothesis `X` at "running a task of the queue `q`", persistently. -/
abbrev RunHyp (q : Val) (X : Cfg I U → QProp I U) : QProp I U :=
  iprop(□ X (S, hl(v(&runTaskV) v(&q)), fun _ => iprop(True)))

/-- The contract of a task `(f, a)` with the resource `P`, for a candidate class `J`: `P` fits at
the rank `r` of the queue, and `f a` is safe from `P`, the permission to put tasks of `J`, and the
hypothesis that running a task of the queue is safe (usable after a step), for every coinduction
hypothesis `X`. -/
def Contract (q : Val) (J : Val → Val → QProp I U → Prop) (f a : Val) (P : QProp I U) : Prop :=
  Fits r P ∧ ∀ X : Cfg I U → QProp I U,
    ⊢ PutSpec S D q J -∗ RunHyp S q X -∗ P -∗
      pwp S (dec D) X S hl(v(&f) v(&a)) (fun _ => iprop(True))

/-- The class of the tasks of the queue `q`: the greatest fixed point of `Contract S D r q`, the
union of its post-fixed points. -/
def TaskClass (q : Val) (f a : Val) (P : QProp I U) : Prop :=
  ∃ J : Val → Val → QProp I U → Prop,
    (∀ f a P, J f a P → Contract S D r q J f a P) ∧ J f a P

end Defs

/-! ## The class of tasks: a greatest fixed point -/

section Class

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {q : Val}

/-- The put permission is antitone in the class. -/
theorem putSpec_anti {J J' : Val → Val → QProp I U → Prop} (h : ∀ f a P, J f a P → J' f a P) :
    PutSpec S D q J' ⊢ PutSpec S D q J := by
  iintro #H
  imodintro
  iintro %f %a %P %hJ HP
  iapply H $$ %f %a %P
  · ipureintro; exact h f a P hJ
  · iexact HP

/-- The contract is monotone in the class: the class occurs only in the put permission, to the
left of a wand. -/
theorem contract_mono {J J' : Val → Val → QProp I U → Prop} (h : ∀ f a P, J f a P → J' f a P)
    {f a : Val} {P : QProp I U} (hc : Contract S D r q J f a P) : Contract S D r q J' f a P := by
  refine ⟨hc.1, fun X => ?_⟩
  iintro HJ' HX HP
  iapply hc.2 X $$ [HJ'] HX HP
  iapply putSpec_anti h
  iexact HJ'

/-- Every post-fixed point of the contract is below the class. -/
theorem le_taskClass {J : Val → Val → QProp I U → Prop}
    (hJ : ∀ f a P, J f a P → Contract S D r q J f a P) {f a : Val} {P : QProp I U}
    (h : J f a P) : TaskClass S D r q f a P :=
  ⟨J, hJ, h⟩

/-- Resumption: a task of the class satisfies the contract at the class. -/
theorem TaskClass.contract {f a : Val} {P : QProp I U} (h : TaskClass S D r q f a P) :
    Contract S D r q (TaskClass S D r q) f a P :=
  let ⟨_, hJ, hfa⟩ := h
  contract_mono (fun _ _ _ h' => le_taskClass hJ h') (hJ f a P hfa)

/-- Deposit: a task that satisfies the contract at the class is in the class. -/
theorem taskClass_of_contract {f a : Val} {P : QProp I U}
    (h : Contract S D r q (TaskClass S D r q) f a P) : TaskClass S D r q f a P :=
  le_taskClass (J := Contract S D r q (TaskClass S D r q))
    (fun _ _ _ h' => contract_mono (fun _ _ _ h'' => TaskClass.contract h'') h') h

/-- The class is a fixed point of the contract: membership is exactly the contract at the class
itself, with no later. -/
theorem taskClass_unfold {f a : Val} {P : QProp I U} :
    TaskClass S D r q f a P ↔ Contract S D r q (TaskClass S D r q) f a P :=
  ⟨TaskClass.contract, taskClass_of_contract⟩

/-- Coinduction, in the strong form: a family whose members satisfy the contract at the family
joined with the class is below the class. -/
theorem taskClass_coind {J : Val → Val → QProp I U → Prop}
    (hJ : ∀ f a P, J f a P →
      Contract S D r q (fun f a P => J f a P ∨ TaskClass S D r q f a P) f a P)
    {f a : Val} {P : QProp I U} (h : J f a P) : TaskClass S D r q f a P :=
  le_taskClass (J := fun f a P => J f a P ∨ TaskClass S D r q f a P)
    (fun f a P h' => h'.elim (hJ f a P) fun h'' =>
      contract_mono (fun _ _ _ => .inr) h''.contract) (.inl h)

/-- A task of the class has a resource that fits at the rank of the queue. -/
theorem TaskClass.fits {f a : Val} {P : QProp I U} (h : TaskClass S D r q f a P) : Fits r P :=
  h.contract.1

/-- Deposit of a task whose weakest precondition needs only its resource. -/
theorem taskClass_of_wp {f a : Val} {P : QProp I U} (hP : Fits r P)
    (h : ⊢ P -∗ wp S (dec D) S hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    TaskClass S D r q f a P := by
  refine taskClass_of_contract ⟨hP, fun X => ?_⟩
  iintro - - HP
  iapply wp_pwp
  iapply h $$ HP

/-- Deposit of a task whose weakest precondition may put tasks of the class, itself included. -/
theorem taskClass_of_putSpec {f a : Val} {P : QProp I U} (hP : Fits r P)
    (h : ⊢ PutSpec S D q (TaskClass S D r q) -∗ P -∗
      wp S (dec D) S hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    TaskClass S D r q f a P := by
  refine taskClass_of_contract ⟨hP, fun X => ?_⟩
  iintro #Hput - HP
  iapply wp_pwp
  iapply h $$ Hput HP

end Class

/-! ## The lock invariant -/

section Inv

variable (S : NSet (IName I)) (D : (r : I) → U (Carrier QBase U r) → QProp I U) (r : I)

/-- The resource of a queued task `t`: `t = (f, a)` with a resource `P` such that the task is in
the class (a pure fact), and `P` itself. -/
abbrev taskRes (q t : Val) : QProp I U :=
  iprop(∃ (f a : Val) (P : QProp I U), ⌜t = hl_val((&f, &a))⌝ ∗ ⌜TaskClass S D r q f a P⌝ ∗ P)

/-- The content of the queue while the lock is free: the cell `c` holds a list of tasks, each with
its resource. -/
abbrev queueContent (c : Loc) (q : Val) : QProp I U :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskRes S D r q t)

/-- The body of the lock invariant of the queue `q` with the lock `l` and the cell `c`: the lock
is taken, or it is free and the queue's content is in the invariant. -/
def queueBody (l c : Loc) (q : Val) : QProp I U :=
  iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent S D r c q))

/-- The resource of a queued task fits at the rank of the queue: the pure guard gives `Fits r P`
(`fits_pure_sep`). -/
theorem fits_taskRes (q t : Val) : Fits r (taskRes S D r q t) :=
  Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
    fits_pure_sep fun _ => fits_pure_sep fun h => h.fits

/-- The body of the lock invariant fits at the rank of the queue. -/
theorem fits_queueBody (l c : Loc) (q : Val) : Fits r (queueBody S D r l c q) :=
  (fits_pointsTo r l _).or ((fits_pointsTo r l _).sep (Fits.exists fun _ =>
    (fits_pointsTo r c _).sep (Fits.bigSepL fun _ t => fits_taskRes S D r q t)))

/-- The rank of the body of the lock invariant is the rank `r` of the queue, given by hand
(instance search does not find the rank of the stored resources, which comes from a pure
guard). -/
instance hasRank_queueBody (l c : Loc) (q : Val) : HasRank (queueBody S D r l c q) r :=
  ⟨fits_queueBody S D r l c q⟩

/-- The queue `q`: a lock `l` and a cell `c`, with the lock invariant at the rank `r`, in the
namespace `N`. Persistent, of rank `Rank.succ r`. -/
abbrev isQueue (N : Name → Prop) (q : Val) : QProp I U :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ invP N (queueBody S D r l c q))

/-- The handle of a queue has the rank `Rank.succ r`. -/
example (N : Name → Prop) (q : Val) : HasRank (isQueue S D r N q) (Rank.succ r) := inferInstance

end Inv

section Acc

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} {l c : Loc} {q : Val}

/-- Allocation of the lock invariant. -/
theorem queueInv_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {E : NSet (IName I)} :
    iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent S D r c q)) ⊢
      fupd S (dec D) E E (invP N (queueBody S D r l c q)) :=
  invP_alloc (D := D) (P := queueBody S D r l c q) hN hNS

/-- The accessor of the lock invariant at the full mask `S`: opening yields the body, with no
later. -/
theorem queueInv_acc (hNS : NSet.Subset (nspace r N) S) :
    invP N (queueBody S D r l c q) ⊢ fupd S (dec D) S (NSet.diff S (nspace r N))
      iprop((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent S D r c q)) ∗
        ((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent S D r c q)) -∗
          fupd S (dec D) (NSet.diff S (nspace r N)) S emp)) :=
  invP_acc (D := D) (P := queueBody S D r l c q) hNS hNS

end Acc

section Tmp
variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm} {Φ : Val → PROP}
variable {X : NSet Nm × Exp × (Val → PROP) → PROP} {e r r' : Exp} {ctx : Exp → Exp}
  {φ : Prop}

/-- A pure step of the first redex into the hypothesis. -/
theorem pwp_pure_reshape_coind [h : Reshape e ctx r] [hp : PureExec φ 1 r r'] (hφ : φ) :
    X (E, ctx r', Φ) ⊢ pwp S d X E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact pwp_pure_step_coind (purePrimStep_fill ctx (PureExec.one_step hφ))

omit [BIAffine PROP] in
/-- `pwp` with `wp` itself as the hypothesis is `wp`. -/
theorem pwp_wp {e : Exp} :
    pwp S d (fun a => wp S d a.1 a.2.1 a.2.2) E e Φ ⊢ wp S d E e Φ :=
  wp_coind_strong (X := fun a => pwp S d (fun a => wp S d a.1 a.2.1 a.2.2) a.1 a.2.1 a.2.2)
    (fun ⟨_, _, _⟩ => pwp_unfold.1.trans (wpPre_mono (fun _ => or_symm) _))

end Tmp

/-! ## The lock, `put` and `take` -/

section Ops

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} {l c : Loc} {q : Val}

variable (S D r N l c q) in
/-- The coinduction hypothesis of `acquire`: its call, with the handle of the lock invariant. -/
abbrev acquireHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (S, hl(v(&acquireV) #l),
    fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContent S D r c q))⌝ ∗
    invP N (queueBody S D r l c q))

/-- One round of `acquire`: exchange `#true` into the lock; with `#true` out, call `acquire`
again (the hypothesis, after the step of the `if`); with `#false` out, the content is taken. -/
theorem acquireHyp_pwp (hNS : NSet.Subset (nspace r N) S) (a : Cfg I U) :
    acquireHyp S D r N l c q a ⊢ pwp S (dec D) (acquireHyp S D r N l c q) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hinv⟩
  subst ha
  hl_rec
  hl_bind
  imod queueInv_acc hNS $$ Hinv with ⟨(Hl | ⟨Hl, Hcont⟩), Hclose⟩
  · iapply wp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply pwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  · iapply wp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pures
    hl_value
    isplitr
    · ipureintro; rfl
    · iexact Hcont

/-- `acquire` spins until the lock is free and then holds the content of the queue
(parameterized coinduction, at its call). -/
theorem acquire_spec (hNS : NSet.Subset (nspace r N) S) :
    invP N (queueBody S D r l c q) ⊢ wp S (dec D) S hl(v(&acquireV) #l)
      (fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContent S D r c q)) := by
  iintro #Hinv
  iapply wp_pcoind (acquireHyp_pwp hNS)
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- `release` puts the content of the queue back and frees the lock. -/
theorem release_spec (hNS : NSet.Subset (nspace r N) S) :
    invP N (queueBody S D r l c q) ⊢ queueContent S D r c q -∗
      wp S (dec D) S hl(v(&releaseV) #l) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #Hinv Hcont
  hl_rec
  imod queueInv_acc hNS $$ Hinv with ⟨(Hl | ⟨Hl, -⟩), Hclose⟩
  · iapply wp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl Hcont]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact Hcont
    imodintro
    ipureintro; rfl
  · iapply wp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl Hcont]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact Hcont
    imodintro
    ipureintro; rfl

/-- The put permission, from the handle of the queue: acquire, push the task with its resource
and its (pure) membership in the class, release. -/
theorem put_spec (hNS : NSet.Subset (nspace r N) S) :
    isQueue S D r N q ⊢ PutSpec S D q (TaskClass S D r q) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩
  subst hq
  imodintro
  iintro %f %a %P %hTC HP
  hl_rec
  hl_pures
  hl_bind
  iapply wp_wand
  isplitl []
  · iapply acquire_spec hNS
    iexact Hinv
  iintro %v ⟨%hv, ⟨%ts, Hc, Hts⟩⟩
  subst hv
  hl_pures
  hl_bind
  iapply wp_load $$ Hc
  iintro Hc
  hl_pures
  hl_bind
  iapply wp_store $$ Hc
  iintro Hc
  hl_pures
  iapply wp_wand
  isplitl [Hc Hts HP]
  · iapply release_spec hNS $$ Hinv
    iexists hl_val((&f, &a)) :: ts
    isplitl [Hc]
    · rw [listVal_cons]
      iexact Hc
    isplitl [HP]
    · iexists f, a, P
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact hTC
      · iexact HP
    · iexact Hts
  · iintro %v -
    itrivial

variable (S D r q) in
/-- The postcondition of `take`: the queue was empty, or a task `t` comes out with its
resource. -/
abbrev takePost (v : Val) : QProp I U :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ taskRes S D r q t)

/-- `take`: acquire, pop the first task if there is one, release. -/
theorem take_spec (hNS : NSet.Subset (nspace r N) S) :
    isQueue S D r N q ⊢ wp S (dec D) S hl(v(&takeV) v(&q)) (takePost S D r q) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩
  subst hq
  hl_rec
  hl_pures
  hl_bind
  iapply wp_wand
  isplitl []
  · iapply acquire_spec hNS
    iexact Hinv
  iintro %v ⟨%hv, ⟨%ts, Hc, Hts⟩⟩
  subst hv
  hl_pures
  hl_bind
  iapply wp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    hl_bind
    iapply wp_wand
    isplitl [Hc Hts]
    · iapply release_spec hNS $$ Hinv
      iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iexact Hts
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      ileft
      ipureintro; rfl
  · rw [listVal_cons]
    icases Hts with ⟨Ht, Hts⟩
    hl_pures
    hl_bind
    iapply wp_store $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply wp_wand
    isplitl [Hc Hts]
    · iapply release_spec hNS $$ Hinv
      iexists ts
      isplitl [Hc]
      · iexact Hc
      · iexact Hts
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      iright
      iexists t
      isplitr
      · ipureintro; rfl
      · iexact Ht

end Ops

/-! ## Running tasks -/

section Run

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} {q : Val}

variable (S D r N q) in
/-- The coinduction hypothesis of `runTask`: its call, with the handle of the queue. -/
abbrev runHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (S, hl(v(&runTaskV) v(&q)), fun _ => iprop(True))⌝ ∗ isQueue S D r N q)

/-- One run: take a task out (closing the invariant), and run it by its contract at the
hypothesis `runHyp` itself, with the put permission from the handle (`put_spec`). -/
theorem runHyp_pwp (hNS : NSet.Subset (nspace r N) S) (a : Cfg I U) :
    runHyp S D r N q a ⊢ pwp S (dec D) (runHyp S D r N q) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hq⟩
  subst ha
  hl_rec
  hl_bind
  iapply wp_wand
  isplitl []
  · iapply take_spec hNS
    iexact Hq
  iintro %v (%hv | ⟨%t, %hv, ⟨%f, %x, %P, %ht, %hTC, HP⟩⟩)
  · subst hv
    hl_pures
    hl_value
    itrivial
  · subst hv ht
    hl_pures
    iapply (hTC.contract.2 (runHyp S D r N q)) $$ [] [] HP
    · iapply put_spec hNS
      iexact Hq
    · imodintro
      isplitr
      · ipureintro; rfl
      · iexact Hq

/-- Running a task of the queue is safe, from the handle alone: parameterized coinduction
(`wp_pcoind`) with the hypothesis `runHyp`, the call of `runTask` with the handle. -/
theorem runTask_spec (hNS : NSet.Subset (nspace r N) S) :
    isQueue S D r N q ⊢ wp S (dec D) S hl(v(&runTaskV) v(&q)) (fun _ => iprop(True)) := by
  iintro #Hq
  iapply wp_pcoind (runHyp_pwp hNS)
  isplitr
  · ipureintro; rfl
  · iexact Hq

/-- Resumption in plain form: a task of the class runs safely from its resource and the handle
of the queue. The contract is used at the hypothesis "`wp` itself" (`pwp_wp`), whose instance at
`runTask` is `runTask_spec`. -/
theorem task_run (hNS : NSet.Subset (nspace r N) S) {f a : Val} {P : QProp I U}
    (h : TaskClass S D r q f a P) :
    isQueue S D r N q ⊢ P -∗ wp S (dec D) S hl(v(&f) v(&a)) (fun _ => iprop(True)) := by
  iintro #Hq HP
  iapply pwp_wp
  iapply (h.contract.2 (fun a => wp S (dec D) a.1 a.2.1 a.2.2)) $$ [] [] HP
  · iapply put_spec hNS
    iexact Hq
  · imodintro
    iapply runTask_spec hNS
    iexact Hq

variable (S D r N q) in
/-- The coinduction hypothesis of the worker: its call, with the handle of the queue. -/
abbrev workerHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (S, hl(v(&workerV) v(&q)), fun _ => iprop(False))⌝ ∗ isQueue S D r N q)

/-- One round of the worker: run a task (`runTask_spec`), then call the worker again. -/
theorem workerHyp_pwp (hNS : NSet.Subset (nspace r N) S) (a : Cfg I U) :
    workerHyp S D r N q a ⊢ pwp S (dec D) (workerHyp S D r N q) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hq⟩
  subst ha
  hl_rec
  hl_bind
  iapply wp_wand
  isplitl []
  · iapply runTask_spec hNS
    iexact Hq
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  isplitr
  · ipureintro; rfl
  · iexact Hq

/-- The worker runs the tasks of the queue for ever: it never returns (postcondition `False`)
and is never stuck. -/
theorem worker_spec (hNS : NSet.Subset (nspace r N) S) :
    isQueue S D r N q ⊢ wp S (dec D) S hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iintro #Hq
  iapply wp_pcoind (workerHyp_pwp hNS)
  isplitr
  · ipureintro; rfl
  · iexact Hq

end Run

/-- Creating a queue: allocate the lock (free) and the cell (the empty list), allocate the lock
invariant (the body depends on the value `q` of the queue, known after the two allocations),
and fork a worker. -/
theorem init_spec {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
    {N : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    ⊢ wp S (dec D) S hl(v(&initV) #()) (fun q => isQueue S D r N q) := by
  hl_rec
  hl_pures
  hl_bind
  iapply wp_alloc
  iintro %c Hc
  hl_bind
  iapply wp_alloc
  iintro %l Hl
  hl_pures
  imod queueInv_alloc (D := D) (r := r) (l := l) (c := c) (q := hl_val((#l, #c))) hN hNS
    $$ [Hl Hc] with #Hinv
  · iright
    isplitl [Hl]
    · iexact Hl
    · iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iempintro
  hl_bind
  iapply wp_fork
  · iapply wp_wand
    isplitl []
    · iapply worker_spec hNS
      iexists l, c
      isplitr
      · ipureintro; rfl
      · iexact Hinv
    · iintro %v H
      iexfalso
      iexact H
  · hl_pures
    hl_value
    iexists l, c
    isplitr
    · ipureintro; rfl
    · iexact Hinv

section Tmp2
variable {B : Type} [UCMRA B] {U : Type → Type}

/-- A satisfiable proposition that owns a tag of some name of rank `r` does not fit at `r`. -/
theorem not_fits_of_entails_exists_tag {r : I} {P : IProp I B U}
    (hP : P ⊢ ∃ (k : IName I) (c : Label I B U), ⌜k.1 = r⌝ ∧ Registry.tag k c)
    {w : World I B U} (hw : P.holds w) : ¬Fits r P := by
  intro hF
  have hv : ✓ w := P.holds_valid hw
  have hs : ✓ sect r (proj r w) := sect_valid (proj_valid hv)
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp (hP _ (hF _ _ hv hs (proj_sect_proj r w).symm hw))
  obtain ⟨⟨s, x⟩, hc⟩ := Pred.exists_holds.mp hk
  obtain ⟨hkr, ht⟩ := Pred.and_holds.mp hc
  obtain ⟨hkr, -⟩ := Pred.pure_holds.mp hkr
  subst hkr
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  change s = k.1 at e
  subst e
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1 k.2
  rw [World.cell_apply_self, sect_eq_glue, glue_snd_of_not_lt _ _ (Rank.lt_irrefl k.1)] at h
  exact Cell.not_tag_ord_unit x h

end Tmp2

/-! ## The boundary: the handle does not fit at the rank of the queue -/

section Boundary

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} {q : Val}

/-- The handle of a queue owns a tag of a name of rank `r`. -/
theorem isQueue_entails_tag :
    isQueue S D r N q ⊢ ∃ (k : IName I) (c : Label I QBase U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro ⟨%l, %c, -, Hinv⟩
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- A resource that gives the handle of the queue and holds somewhere does not fit at the rank
`r` of the queue. -/
theorem not_fits_of_entails_isQueue {P : QProp I U} (hP : P ⊢ isQueue S D r N q)
    {w : World I QBase U} (hw : P.holds w) : ¬Fits r P :=
  not_fits_of_entails_exists_tag (hP.trans isQueue_entails_tag) hw

/-- So no such resource is the stored resource of a task of the queue: a task is given the put
permission and `runTask`, never the handle. -/
theorem not_taskClass_of_entails_isQueue {f a : Val} {P : QProp I U}
    (hP : P ⊢ isQueue S D r N q) {w : World I QBase U} (hw : P.holds w) :
    ¬TaskClass S D r q f a P := fun h => not_fits_of_entails_isQueue hP hw h.fits

/-- The handle of a queue holds at the point world of its tag, for a name `i ∈ N`. -/
theorem isQueue_holds_cell {l c : Loc} {i : Name} (hi : N i) :
    (isQueue S D r N hl_val((#l, #c))).holds
      (World.cell r i (Cell.tag (.inl (repr r (queueBody S D r l c hl_val((#l, #c))))))) := by
  refine (?_ : invP N (queueBody S D r l c hl_val((#l, #c))) ⊢ isQueue S D r N hl_val((#l, #c)))
    _ (invP_holds_cell hi)
  iintro #H
  iexists l, c
  isplitr
  · ipureintro; rfl
  · iexact H

/-- The boundary: the handle of a queue (`q = (#l, #c)`, a nonempty namespace) does not fit at
the rank `r` of its invariant (it fits at `Rank.succ r`). -/
theorem not_fits_isQueue {l c : Loc} (hN : ∃ i, N i) :
    ¬Fits r (isQueue S D r N hl_val((#l, #c))) :=
  let ⟨_, hi⟩ := hN
  not_fits_of_entails_isQueue .rfl (isQueue_holds_cell hi)

end Boundary

end TaskQueue
end NoStepIndex

end

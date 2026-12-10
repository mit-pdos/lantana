import NoStepIndex.Examples.TaskQueueStatic

/-! # Clients of the static queue library: queues created at run time

Two programs that create queues and use them, each verified as one client of the static library
of `Examples/TaskQueueStatic.lean` (one proof against `queueLibIface r γ`, linked once), and safe
from the empty heap.

    spawn     := rec spawn x := let q := init #(); put q (spawn, x)
    mainSpawn := λ _, let q := init #(); put q (spawn, #())
    ping      := rec ping p := put (snd p) (ping, (snd p, fst p))
    mainPing  := λ _, let q1 := init #(); let q2 := init #(); put q1 (ping, (q1, q2))

* **`spawn`** creates a queue each time it runs and puts itself into the new queue, whose worker
  runs it again: the number of queues and of workers is unbounded and not known when the program
  is linked, so the program has no statement against the per-instance interface. Its
  specification as a task (`spawn_spec`, at every argument, against every composable ambient
  interface that contains the interface of the library) is by the coinduction of `pwp`: the rule
  of `init` gives the token of the new queue, and the task put into it is the coinduction
  hypothesis (`spawnHyp_pwp`). `mainSpawn_spec` is one client proof.
* **`ping`** on two queues `(x, y)` puts `ping` on `(y, x)` into `y`, so the task bounces between
  the two queues for ever. Its specification (`ping_spec`) is proved from the two tokens, which are
  persistent and stay in the context of the proof (the coinduction hypothesis `pingHyp` carries
  them); nothing about tokens appears in what the queue stores, the task's `pwp`.
  `mainPing_spec` is one client proof: two creations, then the rule of `put` with the token of
  `q1`.
* **The closed world**: `mainSpawn_safe` and `mainPing_safe` (`pwpAt_adequacy_init`, from the
  empty heap, at the ranks `Nat` with no application labels; the queues at rank `1`, the master
  invariant at rank `2`, the program at the level `3`). The initial base is
  `heapInit (heapOf default) [] (RegCam.free [])`; its free registries give the authority of the
  registry `0` (`tokFree_take`), from which `queueLib_closed` allocates the master invariant and
  links the library. No thread of any reachable configuration is stuck: the main thread, the
  workers of all the queues created, and the tasks they run.

Safety only (partial `pwp`): nothing says that a worker ever runs a task. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueueStatic
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue

/-! ## Programs -/

/-- A task that creates a queue each time it runs, and puts itself into the new queue. -/
def spawnV : Val := hl_val(rec spawn x := let q := v(&initV) #(); v(&putV) q (spawn, x))

/-- Create a queue and put the task `spawn` into it. -/
def mainSpawnV : Val := hl_val(λ _, let q := v(&initV) #(); v(&putV) q (v(&spawnV), #()))

/-- A task on a pair of queues `(x, y)`: put the task on `(y, x)` into `y`. -/
def pingV : Val := hl_val(rec ping p := v(&putV) (snd(p)) (ping, (snd(p), fst(p))))

/-- Create two queues `q1` and `q2`, and put the task `ping` on `(q1, q2)` into `q1`. -/
def mainPingV : Val := hl_val(λ _,
  let q1 := v(&initV) #();
  let q2 := v(&initV) #();
  v(&putV) q1 (v(&pingV), (q1, q2)))

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## A task that creates a queue each time it runs -/

section Spawn

variable [InvGS I QBase U] {r : I} {γ : Nat} {J : QIface I U}

variable (r) in
/-- The coinduction hypothesis of `spawn` at the argument `a`: its call. -/
abbrev spawnHyp (a : Val) : Cfg I U → QProp I U := fun c =>
  iprop(⌜c = (cut r, hl(v(&spawnV) v(&a)), fun _ => iprop(True))⌝)

/-- One call of `spawn`: create a queue (the rule of `init` gives its token), and put `spawn` at
the same argument into it, as the coinduction hypothesis. -/
theorem spawnHyp_pwp [J.Composable] [Iface.Sub (queueLibIface r γ) J] (a : Val) (c : Cfg I U) :
    spawnHyp r a c ⊢ pwpAt r J (spawnHyp r a) c.1 c.2.1 c.2.2 := by
  iintro %hc
  subst hc
  hl_rec
  hl_bind
  iapply pwp_init r (γ := γ)
  iintro %q #Htok
  hl_pures
  iapply pwp_put_tok r (γ := γ)
  isplitl []
  · iexact Htok
  isplitl []
  · ileft
    ipureintro; rfl
  · itrivial

/-- The task `spawn`, at every argument, satisfies the specification of a task against every
composable ambient interface that contains the interface of the library: by the coinduction of
`pwp`, the task put into the new queue is the hypothesis. -/
theorem spawn_spec [J.Composable] [Iface.Sub (queueLibIface r γ) J] (a : Val) :
    ⊢ taskWp r J spawnV a := by
  iapply pwp_pcoind (spawnHyp_pwp (r := r) (γ := γ) (J := J) a)
  ipureintro; rfl

/-- `mainSpawn`, one client proof against the interface of the library: create a queue and put
`spawn` into it. -/
theorem mainSpawn_spec :
    ⊢ pwpAt r (queueLibIface (U := U) r γ) ⊥ (cut r) hl(v(&mainSpawnV) #())
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_init r (γ := γ)
  iintro %q #Htok
  hl_pures
  iapply pwp_put_tok r (γ := γ)
  isplitl []
  · iexact Htok
  isplitl []
  · iright
    iapply spawn_spec (γ := γ)
  · itrivial

end Spawn

/-! ## Two queues, and a task that holds both tokens -/

section Ping

variable [InvGS I QBase U] {r : I} {γ : Nat} {J : QIface I U}

variable (r γ) in
/-- The coinduction hypothesis of `ping`: its call on a pair of registered queues, with their
tokens. -/
abbrev pingHyp : Cfg I U → QProp I U := fun c =>
  iprop(∃ x y : Val, ⌜c = (cut r, hl(v(&pingV) v((&x, &y))), fun _ => iprop(True))⌝ ∗
    tok γ x ∗ tok γ y)

/-- One call of `ping` on `(x, y)`: put `ping` on `(y, x)` into `y`, with the token of `y`; the
task put is the coinduction hypothesis, with both tokens. -/
theorem pingHyp_pwp [J.Composable] [Iface.Sub (queueLibIface r γ) J] (c : Cfg I U) :
    pingHyp r γ c ⊢ pwpAt r J (pingHyp r γ) c.1 c.2.1 c.2.2 := by
  iintro ⟨%x, %y, %hc, #Hx, #Hy⟩
  subst hc
  hl_rec
  hl_pures
  iapply pwp_put_tok r (γ := γ) (q := y) (f := pingV) (a := hl_val((&y, &x)))
  isplitl []
  · iexact Hy
  isplitl []
  · ileft
    iexists y, x
    isplitr
    · ipureintro; rfl
    isplitl []
    · iexact Hy
    · iexact Hx
  · itrivial

/-- The task `ping` on two registered queues satisfies the specification of a task against every
composable ambient interface that contains the interface of the library, from the two tokens
(persistent: they are in the context of the proof, not stored in the queue). -/
theorem ping_spec [J.Composable] [Iface.Sub (queueLibIface r γ) J] {x y : Val} :
    tok γ x ∗ tok γ y ⊢ taskWp r J pingV hl_val((&x, &y)) := by
  iintro ⟨#Hx, #Hy⟩
  iapply pwp_pcoind (pingHyp_pwp (r := r) (γ := γ) (J := J))
  iexists x, y
  isplitr
  · ipureintro; rfl
  isplitl []
  · iexact Hx
  · iexact Hy

/-- `mainPing`, one client proof against the interface of the library: create two queues, and
put `ping` on them into the first. -/
theorem mainPing_spec :
    ⊢ pwpAt r (queueLibIface (U := U) r γ) ⊥ (cut r) hl(v(&mainPingV) #())
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_init r (γ := γ)
  iintro %q1 #Htok1
  hl_pures
  hl_bind
  iapply pwp_init r (γ := γ)
  iintro %q2 #Htok2
  hl_pures
  iapply pwp_put_tok r (γ := γ)
  isplitl []
  · iexact Htok1
  isplitl []
  · iright
    iapply ping_spec (γ := γ)
    isplitl []
    · iexact Htok1
    · iexact Htok2
  · itrivial

end Ping

/-! ## The closed world -/

/-- `mainSpawn` is safe: from the empty heap, however the main thread, the workers of the queues
it creates and the tasks they run interleave, no thread of any reachable configuration is stuck
(`pwpAt_adequacy_init` at the ranks `Nat`, with no application labels, at the level `3`: the
queues at rank `1`, the master invariant at rank `2`, the registry `0` taken from the free
registries of the initial base, the master invariant allocated and the library linked by
`queueLib_closed`). -/
theorem mainSpawn_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainSpawnV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  letI : InvGS Nat QBase NoLabels := ⟨noLabelDec⟩
  refine (pwpAt_adequacy_init (I := Nat) (B := QBase) (U := NoLabels) (b := 3)
    (φ := fun _ => True) (heapInit_tokFree_valid (heapOf default) []) ?_ es' σ' hsteps).1
  refine (ownM_heapInit_tokFree List.nodup_nil (fun _ h => nomatch h)).trans ?_
  iintro ⟨Hσ, -, Hfree⟩
  ihave ⟨-, Hauth⟩ := TokenG.tokFree_take (γ := 0) List.not_mem_nil $$ Hfree
  imodintro
  isplitl [Hσ]
  · iexact Hσ
  · iapply queueLib_closed (r := 1) (N := fun _ => True) (M := fun _ => True)
      (Nat.lt_succ_self 2) exists_not_mem exists_not_mem
    isplitl [Hauth]
    · iexact Hauth
    · iapply mainSpawn_spec

/-- `mainPing` is safe: from the empty heap, no thread of any reachable configuration is stuck
(as `mainSpawn_safe`). -/
theorem mainPing_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainPingV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  letI : InvGS Nat QBase NoLabels := ⟨noLabelDec⟩
  refine (pwpAt_adequacy_init (I := Nat) (B := QBase) (U := NoLabels) (b := 3)
    (φ := fun _ => True) (heapInit_tokFree_valid (heapOf default) []) ?_ es' σ' hsteps).1
  refine (ownM_heapInit_tokFree List.nodup_nil (fun _ h => nomatch h)).trans ?_
  iintro ⟨Hσ, -, Hfree⟩
  ihave ⟨-, Hauth⟩ := TokenG.tokFree_take (γ := 0) List.not_mem_nil $$ Hfree
  imodintro
  isplitl [Hσ]
  · iexact Hσ
  · iapply queueLib_closed (r := 1) (N := fun _ => True) (M := fun _ => True)
      (Nat.lt_succ_self 2) exists_not_mem exists_not_mem
    isplitl [Hauth]
    · iexact Hauth
    · iapply mainPing_spec

end TaskQueueStatic
end NoStepIndex

end

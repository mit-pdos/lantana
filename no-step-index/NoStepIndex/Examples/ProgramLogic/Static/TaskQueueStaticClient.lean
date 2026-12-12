module

public import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueStatic
public import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueClient

/-! # Clients of the static queue library: queues created at run time

Programs that create queues and use them, each verified as one client of the static library of
`Examples/ProgramLogic/Static/TaskQueueStatic.lean` (one proof against `queueLibIface r γ`, linked once), and
safe from the empty heap: two new ones, and the original `main` of
`Examples/ProgramLogic/Library/TaskQueueClient.lean`.

    spawn     := rec spawn x := let q := init #(); put q (spawn, x)
    mainSpawn := λ _, let q := init #(); put q (spawn, #())
    ping      := rec ping p := put (snd p) (ping, (snd p, fst p))
    mainPing  := λ _, let q1 := init #(); let q2 := init #(); put q1 (ping, (q1, q2))
    main      := λ n, let q := init #(); …        (`mainV`, `Examples/ProgramLogic/Library/TaskQueueClient.lean`)

* **`spawn`** creates a queue each time it runs and puts itself into the new queue, whose worker
  runs it again: the number of queues and of workers is unbounded and not known when the program
  is linked, so the program has no statement against the per-instance interface. Its
  specification as a task (`spawn_spec`, at every argument, against every ambient interface
  that contains the interface of the library) is by the coinduction of `pwp`: the rule
  of `init` gives the token of the new queue, and the task put into it is the coinduction
  hypothesis (`spawnHyp_pwp`). `mainSpawn_spec` is one client proof.
* **`ping`** on two queues `(x, y)` puts `ping` on `(y, x)` into `y`, so the task bounces between
  the two queues for ever. Its specification (`ping_spec`) is proved from the two tokens, which are
  persistent and stay in the context of the proof (the coinduction hypothesis `pingHyp` carries
  them); nothing about tokens appears in what the queue stores, the task's `pwp`.
  `mainPing_spec` is one client proof: two creations, then the rule of `put` with the token of
  `q1`.
* **The per-instance client, moved** (`Examples/ProgramLogic/Library/TaskQueueClient.lean`): its tasks, proved
  against every interface that contains the interface `queueIface r q` of their queue, hold against
  every interface that contains the interface of a family of queues over *any* persistent token and
  frames persistent propositions, from the token of the queue (`decr_spec_family`,
  `forever_spec_family`, `helper_spec_family`, `helper2_spec_family`: the `_sub` lemma at
  `queueIface r q ∪ J`, then the bridge `CallSpec.gwp_of_instance`). The token is a variable: no
  ghost registry is used, and the interface need not be composable. At the tokens of the registry
  of the library, these are the forms against the library (`decr_spec_tok`, `forever_spec_tok`,
  `helper_spec_tok`, `helper2_spec_tok`).
  Its program `mainV`, unchanged, is one client of the library (`main_static_spec`): the call
  `init #()` is the creation call (`pwp_init`), which gives the token of `q`; the bridge moves,
  once, to the interface `queueIface r q ∪ queueLibIface r γ`, and the rest is the client part of
  `main_of_kit`, the same lemma (`main_after_init`, against every interface that contains the
  queue's). No task is proved again, and the token is used once.
* **The closed world**: `mainSpawn_safe`, `mainPing_safe` and `main_static_safe`
  (`pwpAt_adequacy_tokAuth_noLabels (GF := Over NoLabels RegF)`, from the empty heap, at the base
  `QBase`, at the ranks `Nat` with no names; the queues at rank `1`, the master invariant at rank
  `2`, the program at the level `3`; the flag of `main` at rank `0`). The free registries of the
  initial base give the authority of the registry `0`, from which `queueLib_closed` allocates the
  master invariant and links the library. No thread of any reachable configuration is stuck: the
  main thread, the workers of all the queues created, and the tasks they run; and `main_static_safe`
  has the statement of `main_safe`: if the main thread of `main n` returns, it returns `1`.

The propositions are `QProp I B GF` (`Examples/ProgramLogic/Library/TaskQueueCode.lean`) over any
base `B` that has a heap and tokens (`TokenIn Val B`). The closed-world statements fix the base
`QBase`.

Safety only (partial `pwp`): nothing says that a worker ever runs a task. -/

@[expose] public noncomputable section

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

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## A task that creates a queue each time it runs -/

section Spawn

variable [LabelGS I B GF U] {r : I} {γ : Nat} {J : QIface I B GF}

variable (r) in
/-- The coinduction hypothesis of `spawn` at the argument `a`: its call. -/
abbrev spawnHyp (a : Val) : Cfg I B GF → QProp I B GF := fun c =>
  iprop(⌜c = (cut r, hl(v(&spawnV) v(&a)), fun _ => iprop(True))⌝)

/-- One call of `spawn`: create a queue (the rule of `init` gives its token), and put `spawn` at
the same argument into it, as the coinduction hypothesis. -/
theorem spawnHyp_pwp [Iface.Sub (queueLibIface r γ) J] (a : Val) (c : Cfg I B GF) :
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
ambient interface that contains the interface of the library: by the coinduction of
`pwp`, the task put into the new queue is the hypothesis. -/
theorem spawn_spec [Iface.Sub (queueLibIface r γ) J] (a : Val) :
    ⊢ taskWp r J spawnV a := by
  iapply pwp_pcoind (spawnHyp_pwp (r := r) (γ := γ) (J := J) a)
  ipureintro; rfl

/-- `mainSpawn`, one client proof against the interface of the library: create a queue and put
`spawn` into it. -/
theorem mainSpawn_spec :
    ⊢ pwpAt r (queueLibIface (B := B) (GF := GF) r γ) ⊥ (cut r) hl(v(&mainSpawnV) #())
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

variable [LabelGS I B GF U] {r : I} {γ : Nat} {J : QIface I B GF}

variable (r γ) in
/-- The coinduction hypothesis of `ping`: its call on a pair of registered queues, with their
tokens. -/
abbrev pingHyp : Cfg I B GF → QProp I B GF := fun c =>
  iprop(∃ x y : Val, ⌜c = (cut r, hl(v(&pingV) v((&x, &y))), fun _ => iprop(True))⌝ ∗
    tok γ x ∗ tok γ y)

/-- One call of `ping` on `(x, y)`: put `ping` on `(y, x)` into `y`, with the token of `y`; the
task put is the coinduction hypothesis, with both tokens. -/
theorem pingHyp_pwp [Iface.Sub (queueLibIface r γ) J] (c : Cfg I B GF) :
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
ambient interface that contains the interface of the library, from the two tokens
(persistent: they are in the context of the proof, not stored in the queue). -/
theorem ping_spec [Iface.Sub (queueLibIface r γ) J] {x y : Val} :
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
    ⊢ pwpAt r (queueLibIface (B := B) (GF := GF) r γ) ⊥ (cut r) hl(v(&mainPingV) #())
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

/-! ## The per-instance client, against the library

The tasks of `Examples/ProgramLogic/Library/TaskQueueClient.lean` are proved against every interface that
contains the interface `queueIface r q` of their queue (`decr_spec_sub`, `forever_spec_sub`,
`helper_spec_sub`, `helper2_spec_sub`). They hold, with no new proof, against every interface that
contains the interface of a family of queues `CallSpec.family tok (queueCalls r)` over any
persistent token `tok` and frames persistent propositions, given the token of the queue
(`decr_spec_family`, …: the `_sub` lemma at `queueIface r q ∪ J`, then the bridge
`CallSpec.gwp_of_instance`). No registry is needed, and `J` need not be composable. The interface of
the library contains the family over the tokens of its registry (`sub_family_of_sub_queueLib`),
whence the forms of the library (`decr_spec_tok`, …). -/

section Family

omit [TokenIn Val B]

variable [LabelGS I B GF U] {r : I} {tok : Val → QProp I B GF} [∀ q, Persistent (tok q)]
  {J : QIface I B GF} [J.PersFrame] [Iface.Sub (CallSpec.family tok (queueCalls r)).iface J]
  {q : Val}

/-- `decr` against a static interface of a family of queues over a persistent token, from the
token of its queue: `decr_spec_sub` at the interface `queueIface r q ∪ J`, then
`CallSpec.gwp_of_instance`. -/
theorem decr_spec_family {Nx : Name → Prop} {x c : Loc} (hr : Rank.zero < r) (n : Int) :
    tok q ∗ decrRes Nx x c ⊢ taskWp r J decrV (decrArg q x c n) :=
  (sep_mono_right (decr_spec_sub (J := queueIface r q ∪ J) hr n)).trans
    CallSpec.gwp_of_instance

/-- The self-putting task against a static interface of a family of queues over a persistent
token, from the token of its queue: `forever_spec_sub`, then `CallSpec.gwp_of_instance`. -/
theorem forever_spec_family : tok q ⊢ taskWp r J foreverV q :=
  (sep_emp.2.trans (sep_mono_right (forever_spec_sub (J := queueIface r q ∪ J)))).trans
    CallSpec.gwp_of_instance

/-- The helper against a static interface of a family of queues over a persistent token, from the
token of its queue: `helper_spec_sub`, then `CallSpec.gwp_of_instance`. -/
theorem helper_spec_family : tok q ⊢ taskWp r J helperV q :=
  (sep_emp.2.trans (sep_mono_right (helper_spec_sub (J := queueIface r q ∪ J)))).trans
    CallSpec.gwp_of_instance

/-- The task that runs two other tasks, one of them under an evaluation context, against a static
interface of a family of queues over a persistent token, from the token of its queue:
`helper2_spec_sub`, then `CallSpec.gwp_of_instance`. -/
theorem helper2_spec_family : tok q ⊢ taskWp r J helper2V q :=
  (sep_emp.2.trans (sep_mono_right (helper2_spec_sub (J := queueIface r q ∪ J)))).trans
    CallSpec.gwp_of_instance

end Family

section PerInstance

variable [LabelGS I B GF U] {r : I} {γ : Nat} {J : QIface I B GF} [J.PersFrame]
  [Iface.Sub (queueLibIface r γ) J] {q : Val}

/-- `decr` against the library, from the token of its queue (`decr_spec_family` at the tokens of
the registry `γ`). -/
theorem decr_spec_tok {Nx : Name → Prop} {x c : Loc} (hr : Rank.zero < r) (n : Int) :
    tok γ q ∗ decrRes Nx x c ⊢ taskWp r J decrV (decrArg q x c n) :=
  haveI := sub_family_of_sub_queueLib (r := r) (γ := γ) (J := J)
  decr_spec_family hr n

/-- The self-putting task against the library, from the token of its queue
(`forever_spec_family`). -/
theorem forever_spec_tok : tok γ q ⊢ taskWp r J foreverV q :=
  haveI := sub_family_of_sub_queueLib (r := r) (γ := γ) (J := J)
  forever_spec_family

/-- The helper against the library, from the token of its queue (`helper_spec_family`). -/
theorem helper_spec_tok : tok γ q ⊢ taskWp r J helperV q :=
  haveI := sub_family_of_sub_queueLib (r := r) (γ := γ) (J := J)
  helper_spec_family

/-- The second helper against the library, from the token of its queue
(`helper2_spec_family`). -/
theorem helper2_spec_tok : tok γ q ⊢ taskWp r J helper2V q :=
  haveI := sub_family_of_sub_queueLib (r := r) (γ := γ) (J := J)
  helper2_spec_family

end PerInstance

section MainStatic

variable [LabelGS I B GF U] {r : I} {γ : Nat} {Nx : Name → Prop}

/-- **The original `main`, one client of the library.** The program `mainV` of
`Examples/ProgramLogic/Library/TaskQueueClient.lean`, unchanged, returns `1`, as one client proof against the
interface of the library at the level `r`. The creation `init #()` is the call of the library
(`pwp_init`), which returns `q` with its token; the bridge `pwp_of_queue` moves, once, to the
interface `queueIface r q ∪ queueLibIface r γ`, where the rest is the client part of `main_of_kit`
(`main_after_init`, against every interface that contains the queue's). -/
theorem main_static_spec (hr : Rank.zero < r) (hNx : NSet.Infinite Nx)
    (n : Int) :
    ⊢ pwpAt r (queueLibIface (B := B) (GF := GF) r γ) ⊥ (cut r) hl(v(&mainV) #n)
      (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  hl_rec
  hl_bind
  iapply pwp_init r (γ := γ)
  iintro %q #Htok
  iapply pwp_of_queue r (γ := γ) (q := q)
  isplitr
  · iexact Htok
  iapply main_after_init hr hNx n

end MainStatic

/-! ## The closed world -/

/-- `mainSpawn` is safe: from the empty heap, however the main thread, the workers of the queues it
creates and the tasks they run interleave, no thread of any reachable configuration is stuck
(`pwpAt_adequacy_tokAuth_noLabels (GF := Over NoLabels RegF)` at the base `QBase`, at the ranks
`Nat`, with no names, at the level `3`: the queues at rank `1`, the master invariant at rank `2`,
the registry `0` taken from the free registries of the initial base, the master invariant
allocated and the library linked by `queueLib_closed`). -/
theorem mainSpawn_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainSpawnV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  refine (pwpAt_adequacy_tokAuth_noLabels (I := Nat) (G := RegCam Val) (b := 3)
    (GF := Over NoLabels RegF) (φ := fun _ => True) ?_ es' σ' hsteps).1
  intro _
  iintro Hauth
  iapply queueLib_closed (r := 1) (N := fun _ => True) (M := fun _ => True)
    (Nat.lt_succ_self 2) NSet.infinite_univ NSet.infinite_univ
  isplitl [Hauth]
  · iexact Hauth
  · iapply mainSpawn_spec

/-- `mainPing` is safe: from the empty heap, no thread of any reachable configuration is stuck
(as `mainSpawn_safe`). -/
theorem mainPing_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainPingV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  refine (pwpAt_adequacy_tokAuth_noLabels (I := Nat) (G := RegCam Val) (b := 3)
    (GF := Over NoLabels RegF) (φ := fun _ => True) ?_ es' σ' hsteps).1
  intro _
  iintro Hauth
  iapply queueLib_closed (r := 1) (N := fun _ => True) (M := fun _ => True)
    (Nat.lt_succ_self 2) NSet.infinite_univ NSet.infinite_univ
  isplitl [Hauth]
  · iexact Hauth
  · iapply mainPing_spec

/-- The original `main` of `Examples/ProgramLogic/Library/TaskQueueClient.lean`, as a client of the library, is
safe: from the empty heap, no thread of any reachable configuration of `main n` is stuck, and if the
main thread returns, it returns `1` (the statement of `main_safe`; as `mainSpawn_safe`, with the
flag at rank `0`, the queue at rank `1`, the master invariant at rank `2`, the program at the
level `3`). -/
theorem main_static_safe (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) := by
  refine pwpAt_adequacy_tokAuth_noLabels (I := Nat) (G := RegCam Val) (b := 3)
    (GF := Over NoLabels RegF) (φ := fun v => v = hl_val(#1)) ?_ es' σ' hsteps
  intro _
  iintro Hauth
  iapply queueLib_closed (r := 1) (N := fun _ => True) (M := fun _ => True)
    (Nat.lt_succ_self 2) NSet.infinite_univ NSet.infinite_univ
  isplitl [Hauth]
  · iexact Hauth
  · iapply main_static_spec (Nx := fun _ => True) Nat.zero_lt_one NSet.infinite_univ n

end TaskQueueStatic
end NoStepIndex

end

end

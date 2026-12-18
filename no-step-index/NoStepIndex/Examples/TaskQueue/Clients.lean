module

public import NoStepIndex.HeapLang.Lib.TaskQueue

/-! # Clients of a task queue

Clients written once against the interface of a task queue, `[Q : TaskQueue S]`
(`HeapLang/Lib/TaskQueue.lean`), and closed at two implementations in
`Examples/TaskQueue/Closed.lean`. A task is a stored program whose claim is known from what it
owns; what it owns may include the handle of the queue, so that it may put tasks into the queue,
itself among them.

Three tasks, each with the known claim of what it owns:
- the pump `twice S` on the queue `q` runs two tasks of `q` (`twice_known`, by
  `Sig.known_intro_pure_step`);
- the counter `repeatInc S` on `(q, l)` increments the cell `l` and puts itself back into `q`
  (`repeatInc_known`, by `Sig.known_cofix_pure_step`: its claim is the recursive hypothesis);
- the adapter `through` on `(x, a)` runs the task stored in the cell `x` at `a`
  (`through_known`).

The application (`application`) starts a queue, puts the counter and the adapter of the pump into
it, runs a task and returns `#37` (`application_spec`). The pair (`member`) is two tasks on one
cell, each of which increments the cell and puts the other: their claims are known together, by
coinduction over the family of both (`member_known`, by `Sig.known_cofix_map_pure_step`, whose
families are found from the statement for every member); a program puts the first and runs a
task (`pairMain_spec`).

A client that puts a known task is a triple at every generated knowledge `G`, under
`[S.Generated G]`, where a known claim is a claim of `G` (`Sig.known_le`), and is closed at what
is known by `Sig.triple_adequacy`.

## Main statements
`twice_known`, `repeatInc_known`, `through_known`, `application_spec`, `member_known`,
`pairMain_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.TaskQueue.Clients
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Formula
open HeapLang
open HeapLang.TaskQueue (task)
open scoped Sig

variable {S : Sig}

/-! ## Three tasks -/

/-- The pump: run two tasks of the queue `q`. -/
def twice (S : Sig) [Q : TaskQueue S] : Val :=
  hl_val(λ q, v(&Q.run) q; v(&Q.run) q)

/-- The counter: on `(q, l)`, increment the cell `l` and put itself back into the queue `q`. -/
def repeatInc (S : Sig) [Q : TaskQueue S] : Val :=
  hl_val(rec f p := snd(p) ← !snd(p) + #1; v(&Q.put) (fst(p)) (f, p))

/-- The adapter: on `(x, a)`, run the task stored in the cell `x` at `a`. -/
def through : Val := hl_val(λ p, (!fst(p)) (snd(p)))

/-- The adapter on a cell holding a task function `f` runs at `a` if the task of `f` at `a`
does. -/
theorem through_known (x : Loc) (f a : Val) :
    x ↦ f ∗ known(task f a) ⊢ known(task through hl_val((#x, &a))) := by
  refine Sig.known_intro_pure_step fun G _ => ?_
  iintro ⟨Hx, Ht⟩
  wp_pures
  wp_load
  wp_pures
  ihave Ht := Sig.known_le (G := G) (task f a) $$ Ht
  wp_apply Sig.known_wp $$ Ht with %v -
  itrivial

variable [Q : TaskQueue S]

/-- The pump on a queue runs: it runs two tasks of the queue. -/
theorem twice_known (q : Val) : Q.isQueue q ⊢ known(task (twice S) q) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro #Hq
  wp_apply TaskQueue.run_spec $$ Hq with %v -
  wp_pures
  wp_apply TaskQueue.run_spec $$ Hq with %v -
  itrivial

/-- The counter on a queue and a cell holding an integer runs: it increments the cell and puts
itself back, its claim the recursive hypothesis. -/
theorem repeatInc_known (q : Val) (l : Loc) :
    Q.isQueue q ∗ (∃ n : Int, l ↦ hl_val(#n)) ⊢ known(task (repeatInc S) hl_val((&q, #l))) := by
  refine Sig.known_cofix_pure_step fun _ _ IH => ?_
  iintro ⟨#Hq, %n, Hl⟩
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_apply Q.put_spec q (repeatInc S) hl_val((&q, #l)) $$ [Hl] with -
  · iframe Hq
    iapply IH
    iframe Hq
    iexists n + 1
    iexact Hl
  itrivial

/-! ## The application -/

/-- The application: start a queue, allocate the cell of the counter and the cell of the pump,
put the counter and the pump behind the adapter, run a task, return `#37`. -/
def application (S : Sig) [Q : TaskQueue S] : Exp :=
  hl(let q := v(&Q.start) #(); let y := ref(#0); let x := ref(v(&(twice S)));
    v(&Q.put) q (v(&(repeatInc S)), (q, y));
    v(&Q.put) q (v(&through), (x, q));
    v(&Q.run) q; #37)

/-- The application returns `#37`, at every generated knowledge, where the known claims of its
tasks are claims of the knowledge. -/
theorem application_spec {G : S.Know} [S.Generated G] :
    {{ emp }} (application S) @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#37)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold application
  wp_apply TaskQueue.start_spec with %q #Hq
  wp_pures
  wp_alloc y with Hy
  wp_pures
  wp_alloc x with Hx
  wp_pures
  wp_apply Q.put_spec q (repeatInc S) hl_val((&q, #y)) $$ [Hy] with -
  · iframe Hq
    iapply Sig.known_le
    iapply repeatInc_known
    iframe Hq
    iexists 0
    iexact Hy
  wp_pures
  wp_apply Q.put_spec q through hl_val((#x, &q)) $$ [Hx] with -
  · iframe Hq
    iapply Sig.known_le
    iapply through_known
    iframe Hx
    iapply twice_known $$ Hq
  wp_pures
  wp_apply TaskQueue.run_spec $$ Hq with %v -
  wp_pures
  iapply HΦ
  ipureintro; rfl

/-! ## The pair -/

variable (S) in
/-- The member `b` of the pair: on `((q, l), (f, g))` it increments the cell `l` and puts the
other member on the same argument into the queue `q`, `g` for `true` and `f` for `false`. -/
def member : Bool → Val
  | true => hl_val(λ p, snd(fst(p)) ← !snd(fst(p)) + #1; v(&Q.put) (fst(fst(p))) (snd(snd(p)), p))
  | false => hl_val(λ p, snd(fst(p)) ← !snd(fst(p)) + #1; v(&Q.put) (fst(fst(p))) (fst(snd(p)), p))

variable (S) in
/-- The body of the member `b` on the argument `p`. -/
def memberBody (p : Val) : Bool → Exp
  | true => hl(snd(fst(v(&p))) ← !snd(fst(v(&p))) + #1;
      v(&Q.put) (fst(fst(v(&p)))) (snd(snd(v(&p))), v(&p)))
  | false => hl(snd(fst(v(&p))) ← !snd(fst(v(&p))) + #1;
      v(&Q.put) (fst(fst(v(&p)))) (fst(snd(v(&p))), v(&p)))

/-- The member `b` on `p` steps purely to its body. -/
theorem member_beta (p : Val) (b : Bool) :
    hl(v(&(member S b)) v(&p)) -ᵖ-> memberBody S p b := by
  cases b <;> pure_step

variable (S) in
/-- The argument of both members: the queue `q`, the cell `l` and the two members. -/
abbrev pairArg (q : Val) (l : Loc) : Val :=
  hl_val(((&q, #l), (&(member S true), &(member S false))))

/-- What the member `b` owns: the handle of the queue, and the cell `l` at an even integer for
`true`, at an odd one for `false`. -/
abbrev capture (q : Val) (l : Loc) (b : Bool) : S.iProp :=
  iprop(Q.isQueue q ∗ ∃ n : Int, ⌜n % 2 = bif b then 0 else 1⌝ ∗ l ↦ hl_val(#n))

/-- Each member of the pair runs from what it owns: both claims at once, since each member puts
the other. -/
theorem member_known (q : Val) (l : Loc) :
    ∀ b, capture q l b ⊢ known(task (member S b) (pairArg S q l)) := by
  refine Sig.known_cofix_map_pure_step (fun G _ IH b => ?_) (member_beta _)
  cases b <;>
  · iintro ⟨#Hq, %n, %hn, Hl⟩
    unfold memberBody
    wp_pures
    wp_load
    wp_pures
    wp_store
    wp_pures
    wp_apply Q.put_spec $$ [Hl] with -
    · iframe Hq
      iapply IH
      unfold capture
      iframe Hq
      iexists n + 1
      iframe Hl
      ipureintro; simp only [Bool.cond_true, Bool.cond_false] at hn ⊢; omega
    itrivial

/-- The program of the pair: start a queue, allocate a cell holding `#0`, put the member `true`
into the queue, and run a task. -/
def pairMain (S : Sig) [Q : TaskQueue S] : Exp :=
  hl(let q := v(&Q.start) #(); let x := ref(#0);
    v(&Q.put) q (v(&(member S true)), ((q, x), (v(&(member S true)), v(&(member S false)))));
    v(&Q.run) q)

/-- The program of the pair is safe, at every generated knowledge. -/
theorem pairMain_spec {G : S.Know} [S.Generated G] :
    {{ emp }} (pairMain S) @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ - HΦ
  unfold pairMain
  wp_apply TaskQueue.start_spec with %q #Hq
  wp_pures
  wp_alloc l with Hl
  wp_pures
  wp_apply Q.put_spec q (member S true) (pairArg S q l) $$ [Hl] with -
  · iframe Hq
    iapply Sig.known_le
    iapply member_known
    unfold capture
    iframe Hq
    iexists 0
    iframe Hl
    ipureintro; rfl
  wp_pures
  wp_apply TaskQueue.run_spec $$ Hq with %v -
  iapply HΦ
  itrivial

end Examples.TaskQueue.Clients
end NoStepIndex

end

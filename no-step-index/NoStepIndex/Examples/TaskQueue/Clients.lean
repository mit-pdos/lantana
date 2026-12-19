module

public import NoStepIndex.HeapLang.Lib.TaskQueue

/-! # Clients of a task queue

Clients written once against the interface of a task queue, closed at two implementations in
`Examples/TaskQueue/Closed.lean`. Their tasks own the handle of the queue and put tasks into it,
themselves among them: the counter `repeatInc S` puts itself back (`repeatInc_known`, by
`Sig.known_cofix_pure_step`), and the two members of a pair each put the other, their claims known
together by coinduction over the family of both (`member_known`, by
`Sig.known_cofix_map_pure_step`).

## Main statements
`application_spec`, `pairMain_spec` -/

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
  hl_val(λ q, &Q.run q; &Q.run q)

/-- The counter: on `(q, l)`, increment the cell `l` and put itself back into the queue `q`. -/
def repeatInc (S : Sig) [Q : TaskQueue S] : Val :=
  hl_val(rec f p := snd(p) ← !snd(p) + #1; &Q.put (fst(p)) (f, p))

/-- The adapter: on `(x, a)`, run the task stored in the cell `x` at `a`. -/
def through : Val := hl_val(λ p, (!fst(p)) (snd(p)))

theorem through_known (x : Loc) (f a : Val) :
    x ↦ f ∗ known(task f a) ⊢ known(task through hl_val((#x, &a))) := by
  refine Sig.known_intro_pure_step fun G _ => ?_
  iintro ⟨Hx, Ht⟩
  wp_load
  wp_pures
  wp_apply Sig.known_wp $$ Ht with %v -
  itrivial

variable [Q : TaskQueue S]

theorem twice_known (q : Val) : Q.isQueue q ⊢ known(task (twice S) q) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro #Hq
  wp_apply TaskQueue.run_spec $$ Hq with %v -
  wp_smart_apply TaskQueue.run_spec $$ Hq with %v -
  itrivial

theorem repeatInc_known (q : Val) (l : Loc) :
    Q.isQueue q ∗ (∃ n : Int, l ↦ hl_val(#n)) ⊢ known(task (repeatInc S) hl_val((&q, #l))) := by
  refine Sig.known_cofix_pure_step fun _ _ IH => ?_
  iintro ⟨#Hq, %n, Hl⟩
  wp_load
  wp_store
  wp_smart_apply Q.put_spec $$ [$Hq Hl] with -
  · iapply IH
    iframe Hq
    iexists n + 1
    iexact Hl
  itrivial

/-! ## The application -/

/-- The application: start a queue, allocate the cell of the counter and the cell of the pump,
put the counter and the pump behind the adapter, run a task, return `#37`. -/
def application (S : Sig) [Q : TaskQueue S] : Exp :=
  hl(let q := &Q.start #(); let y := ref(#0); let x := ref(&(twice S));
    &Q.put q (&(repeatInc S), (q, y));
    &Q.put q (&through, (x, q));
    &Q.run q; #37)

theorem application_spec {G : S.Know} [S.Generated G] :
    {{ emp }} (application S) @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#37)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold application
  wp_apply TaskQueue.start_spec with %q #Hq
  wp_alloc y with Hy
  wp_alloc x with Hx
  wp_smart_apply Q.put_spec $$ [$Hq Hy] with -
  · iapply Sig.known_le
    iapply repeatInc_known
    iframe Hq
    iexists 0
    iexact Hy
  wp_smart_apply Q.put_spec $$ [$Hq Hx] with -
  · iapply Sig.known_le
    iapply through_known
    iframe Hx
    iapply twice_known $$ Hq
  wp_smart_apply TaskQueue.run_spec $$ Hq with %v -
  wp_pures
  iapply HΦ
  ipureintro; rfl

/-! ## The pair -/

variable (S) in
/-- The member `b` of the pair: on `((q, l), (f, g))` it increments the cell `l` and puts the
other member on the same argument into the queue `q`, `g` for `true` and `f` for `false`. -/
def member : Bool → Val
  | true => hl_val(λ p, snd(fst(p)) ← !snd(fst(p)) + #1; &Q.put (fst(fst(p))) (snd(snd(p)), p))
  | false => hl_val(λ p, snd(fst(p)) ← !snd(fst(p)) + #1; &Q.put (fst(fst(p))) (fst(snd(p)), p))

variable (S) in
/-- The body of the member `b` on the argument `p`: an abbreviation, so that the proof mode runs
the body that a call of the member steps to. -/
abbrev memberBody (p : Val) : Bool → Exp
  | true => hl(snd(fst(&p)) ← !snd(fst(&p)) + #1;
      &Q.put (fst(fst(&p))) (snd(snd(&p)), &p))
  | false => hl(snd(fst(&p)) ← !snd(fst(&p)) + #1;
      &Q.put (fst(fst(&p))) (fst(snd(&p)), &p))

theorem member_beta (p : Val) (b : Bool) :
    hl(&(member S b) &p) -ᵖ-> memberBody S p b := by
  cases b <;> pure_step

variable (S) in
/-- The argument of both members: the queue `q`, the cell `l` and the two members. -/
abbrev pairArg (q : Val) (l : Loc) : Val :=
  hl_val(((&q, #l), (&(member S true), &(member S false))))

theorem member_known (q : Val) (l : Loc) :
    ∀ b, Q.isQueue q ∗ (∃ n : Int, ⌜n % 2 = bif b then 0 else 1⌝ ∗ l ↦ hl_val(#n)) ⊢
      known(task (member S b) (pairArg S q l)) := by
  refine Sig.known_cofix_map_pure_step (fun G _ IH b => ?_) (member_beta _)
  cases b <;>
  · iintro ⟨#Hq, %n, %hn, Hl⟩
    wp_load
    wp_store
    wp_smart_apply Q.put_spec $$ [$Hq Hl] with -
    · iapply IH
      iframe Hq
      iexists n + 1
      iframe Hl
      ipureintro; grind
    itrivial

/-- The program of the pair: start a queue, allocate a cell holding `#0`, put the member `true`
into the queue, and run a task. -/
def pairMain (S : Sig) [Q : TaskQueue S] : Exp :=
  hl(let q := &Q.start #(); let x := ref(#0);
    &Q.put q (&(member S true), ((q, x), (&(member S true), &(member S false))));
    &Q.run q)

theorem pairMain_spec {G : S.Know} [S.Generated G] :
    {{ emp }} (pairMain S) @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ - HΦ
  unfold pairMain
  wp_apply TaskQueue.start_spec with %q #Hq
  wp_alloc l with Hl
  wp_smart_apply Q.put_spec $$ [$Hq Hl] with -
  · iapply Sig.known_le
    iapply member_known
    iframe Hq
    iexists 0
    iframe Hl
    ipureintro; rfl
  wp_smart_apply TaskQueue.run_spec $$ Hq with %v -
  iapply HΦ
  itrivial

end Examples.TaskQueue.Clients
end NoStepIndex

end

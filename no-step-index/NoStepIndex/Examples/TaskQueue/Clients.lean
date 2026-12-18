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
it, runs a task and returns `#37` (`application_wp`). The pair (`member`) is two tasks on one
cell, each of which increments the cell and puts the other: their claims are known together, by
coinduction over the family of both (`known_cofix_map_pure_step`, in the section "To move to the
interface"); a program puts the first and runs a task (`pairMain_wp`).

A client that puts a known task is stated at what is known, `⊢ WP e {{ v, Φ v }}`, whose claims
are the known claims, and closed by `Sig.wp_adequacy`: a triple holds at every knowledge `G`, and
a known claim is a claim of `G` when `G` is generated (`Sig.known_le`).

## To move to the interface

`known_cofix_map_pure_step`, the coinduction over a family of call claims by a pure step of each:
the interface has the rule for one claim (`Sig.known_cofix_pure_step`), and the pair needs the
claims of its two members at once, since the proof of each puts the other. The goal it is applied
to: `capture q l b ⊢ known(task (member S b) (pairArg S q l))` for `b : Bool`. The families of
masks, programs and postconditions are given at the use: Lean does not find a family from its
instance at one index.

## Main statements
`twice_known`, `repeatInc_known`, `through_known`, `application_wp`,
`known_cofix_map_pure_step`, `member_known`, `pairMain_wp` -/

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

/-! ## To move to the interface -/

/-- Coinduction over a family of call claims, by a pure step of each program `e i` to `e' i`:
the claim of every index is known from the resource `R i` if, at every generated knowledge `G`
at which every `R j` gives the claim of `j`, the reduct of every index runs at `G`, with what its
postcondition means. -/
theorem known_cofix_map_pure_step {α : Type} {E : α → NSet Name} {e e' : α → Exp}
    {p : α → Val → S.Code} {P : α → Val → S.Know → S.iProp} [h : ∀ i v, (p i v).Means (P i v)]
    {R : α → S.iProp}
    (hR : ∀ G [S.Generated G], (∀ j, R j ⊢ G (S.callClaim (E j) (e j) (p j))) →
      ∀ i, R i ⊢ S.wpAt G (E i) (e' i) fun v => P i v G)
    (hstep : ∀ i, e i -ᵖ-> e' i) (i : α) :
    R i ⊢ S.known (S.callClaim (E i) (e i) (p i)) :=
  S.theory.known_cofix_map (fun i => S.callClaim (E i) (e i) (p i))
    (fun G hG hself i => by
      have hP : (fun v => (p i v).pred G) = fun v => P i v G :=
        funext fun v => congrFun (h i v).pred_eq G
      exact (hP ▸ @hR G ⟨hG⟩ hself i).trans (S.theory.valid_of_pure_step (hstep i))) i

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

/-- The application is safe and returns `#37`. -/
theorem application_wp : ⊢ WP (application S) {{ v, ⌜v = hl_val(#37)⌝ }} := by
  unfold application
  wp_apply TaskQueue.start_spec with %q #Hq
  wp_pures
  wp_alloc y with Hy
  wp_pures
  wp_alloc x with Hx
  wp_pures
  wp_apply Q.put_spec q (repeatInc S) hl_val((&q, #y)) $$ [Hy] with -
  · iframe Hq
    iapply repeatInc_known
    iframe Hq
    iexists 0
    iexact Hy
  wp_pures
  wp_apply Q.put_spec q through hl_val((#x, &q)) $$ [Hx] with -
  · iframe Hq
    iapply through_known
    iframe Hx
    iapply twice_known $$ Hq
  wp_pures
  wp_apply TaskQueue.run_spec $$ Hq with %v -
  wp_pures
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
theorem member_known (q : Val) (l : Loc) (b : Bool) :
    capture q l b ⊢ known(task (member S b) (pairArg S q l)) := by
  refine known_cofix_map_pure_step (E := fun _ => ⊤)
    (e := fun b => hl(v(&(member S b)) v(&(pairArg S q l)))) (p := fun _ _ => code(True))
    (R := capture q l) (fun G _ IH b => ?_) (fun b => member_beta _ b) b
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

/-- The program of the pair is safe. -/
theorem pairMain_wp : ⊢ WP (pairMain S) {{ _v, True }} := by
  unfold pairMain
  wp_apply TaskQueue.start_spec with %q #Hq
  wp_pures
  wp_alloc l with Hl
  wp_pures
  wp_apply Q.put_spec q (member S true) (pairArg S q l) $$ [Hl] with -
  · iframe Hq
    iapply member_known
    unfold capture
    iframe Hq
    iexists 0
    iframe Hl
    ipureintro; rfl
  wp_pures
  wp_apply TaskQueue.run_spec $$ Hq with %v -
  itrivial

end Examples.TaskQueue.Clients
end NoStepIndex

end

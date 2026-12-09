import NoStepIndex.Fixpoint.BIFix

/-! # Linking through a mixed fixed point

Linking composes with a weakest precondition that is inductive in its steps and coinductive at
named points, provided the interface operation ends at a named point. Abstractly: a thread-level
judgment that may also perform interface operations links to a machine-level judgment, given that
each step, each named point and each interface operation is implemented at the machine level.

On families `A → PROP`, the *mixed fixed point* `mixedFix F C` of a step operator `F` and an
operator `C` of named points is the greatest fixed point, in `W`, of the least fixed point, in
`V`, of `F V ∨ C W`: finitely many steps (`F`, inductive) between two named points (`C`, at which
the proof may continue coinductively). The thread level is
`mixedFix Ft (fun W a => Ct W a ∨ Jt W a)`, with the interface `Jt` beside the named points; the
machine level is `mixedFix Fh Ch`. `mixedFix_link` proves `R ∗ thread a ⊢ machine a` from the
three implementations: a thread step by a machine step, a thread named point by a machine named
point, and an interface operation by finitely many machine steps that end at a machine named
point in the linked family `R ∗ thread` (the proof is coinduction on the machine level with that
family, then induction on the inner least fixed point of the thread level). The resource `R`
need not be persistent here: the hypotheses distribute it, which for a step that forks threads
is where persistence is used. -/

namespace NoStepIndex
open Iris BI

variable {PROP : Type _} [BI PROP] {A : Type _}

/-- The mixed fixed point of a step operator `F` (inductive) and an operator `C` of named points
(coinductive): the greatest fixed point, in `W`, of the least fixed point, in `V`, of
`F V ∨ C W`. -/
def mixedFix (F C : (A → PROP) → A → PROP) : A → PROP :=
  gfp fun W => lfp fun V a => iprop(F V a ∨ C W a)

variable {F C : (A → PROP) → A → PROP}

/-- The outer operator of the mixed fixed point is monotone. -/
theorem mixedFix_mono (hF : Mono F) (hC : Mono C) :
    Mono (fun W => lfp fun V (a : A) => iprop(F V a ∨ C W a)) :=
  fun W W' h a => lfp_mono (F := fun V a => iprop(F V a ∨ C W a))
    (G := fun V a => iprop(F V a ∨ C W' a)) (fun _ _ hV a => or_mono (hF hV a) .rfl)
    (fun _ a => or_mono .rfl (hC h a)) a

/-- The mixed fixed point unfolds to the least fixed point of its steps, ending at its named
points. -/
theorem mixedFix_unfold (hF : Mono F) (hC : Mono C) (a : A) :
    mixedFix F C a ⊣⊢ lfp (fun V a => iprop(F V a ∨ C (mixedFix F C) a)) a :=
  gfp_unfold (mixedFix_mono hF hC) a

/-- Coinduction for the mixed fixed point: a family from which finitely many steps reach a
named point in the family is below the mixed fixed point. -/
theorem mixedFix_coind {Y : A → PROP} (h : ∀ a, Y a ⊢ lfp (fun V a => iprop(F V a ∨ C Y a)) a)
    (a : A) : Y a ⊢ mixedFix F C a :=
  gfp_coind h a

/-- Linking through a mixed fixed point: a thread-level judgment with the interface `Jt`, with
`R`, is the machine-level judgment, if a thread step is implemented by a machine step (`hF`), a
thread named point by a machine named point (`hC`), and an interface operation by finitely many
machine steps that end at a machine named point in the linked family `R ∗ thread` (`hJ`). -/
theorem mixedFix_link {Ft Ct Jt Fh Ch : (A → PROP) → A → PROP} {R : PROP}
    (hFt : Mono Ft) (hCt : Mono Ct) (hJt : Mono Jt) (hFh : Mono Fh)
    (hF : ∀ V a, R ∗ Ft V a ⊢ Fh (fun a => iprop(R ∗ V a)) a)
    (hC : ∀ W a, R ∗ Ct W a ⊢ Ch (fun a => iprop(R ∗ W a)) a)
    (hJ : ∀ a, R ∗ Jt (mixedFix Ft fun W a => iprop(Ct W a ∨ Jt W a)) a ⊢
      lfp (fun V a => iprop(Fh V a ∨
        Ch (fun a => iprop(R ∗ mixedFix Ft (fun W a => iprop(Ct W a ∨ Jt W a)) a)) a)) a)
    (a : A) :
    R ∗ mixedFix Ft (fun W a => iprop(Ct W a ∨ Jt W a)) a ⊢ mixedFix Fh Ch a := by
  have hCJ : Mono (fun W (a : A) => iprop(Ct W a ∨ Jt W a)) :=
    fun _ _ h a => or_mono (hCt h a) (hJt h a)
  have hL : Mono (fun V (a : A) => iprop(Fh V a ∨
      Ch (fun a => iprop(R ∗ mixedFix Ft (fun W a => iprop(Ct W a ∨ Jt W a)) a)) a)) :=
    fun _ _ h a => or_mono (hFh h a) .rfl
  -- Induction on the inner least fixed point of the thread level, into the machine level's
  -- inner least fixed point at the linked family, under the resource `R`.
  have key : ∀ a, lfp (fun V a => iprop(Ft V a ∨
      (Ct (mixedFix Ft fun W a => iprop(Ct W a ∨ Jt W a)) a ∨
        Jt (mixedFix Ft fun W a => iprop(Ct W a ∨ Jt W a)) a))) a ⊢
      iprop(R -∗ lfp (fun V a => iprop(Fh V a ∨
        Ch (fun a => iprop(R ∗ mixedFix Ft (fun W a => iprop(Ct W a ∨ Jt W a)) a)) a)) a) :=
    lfp_ind fun a => or_elim
      (wand_intro_left <| (hF _ a).trans <|
        (hFh (fun _ => wand_elim_right) a).trans (or_intro_l.trans (lfp_fold hL a)))
      (or_elim (wand_intro_left <| (hC _ a).trans (or_intro_r.trans (lfp_fold hL a)))
        (wand_intro_left (hJ a)))
  exact mixedFix_coind (C := Ch)
    (Y := fun a => iprop(R ∗ mixedFix Ft (fun W a => iprop(Ct W a ∨ Jt W a)) a))
    (fun a => (sep_mono_right (((mixedFix_unfold hFt hCJ a).1).trans (key a))).trans
      wand_elim_right) a

end NoStepIndex

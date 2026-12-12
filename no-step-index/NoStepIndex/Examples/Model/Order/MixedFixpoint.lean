module

public import NoStepIndex.Model.Order.BIFix
public import NoStepIndex.Model.Tower.FitsFix

/-! # Mixed fixed points: linking, and fitting at a rank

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
is where persistence is used.

The last section places the mixed fixed point in the tower: it fits at a rank when its operators
preserve fitting (`fits_mixedFix_of`). Everything here is order theory over a logic and the
tower; no program is mentioned. The weakest precondition of this kind, with the step functional
`wpPre` as its step operator, is in `NoStepIndex/Examples/ProgramLogic/Compose/MixedFixpoint.lean`. This file
is a note: no file of the library imports it. -/

@[expose] public noncomputable section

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
theorem mixedFix_mono (hC : Mono C) :
    Mono (fun W => lfp fun V (a : A) => iprop(F V a ∨ C W a)) :=
  fun W W' h a => lfp_mono (F := fun V a => iprop(F V a ∨ C W a))
    (G := fun V a => iprop(F V a ∨ C W' a)) (fun _ a => or_mono .rfl (hC h a)) a

/-- The mixed fixed point unfolds to the least fixed point of its steps, ending at its named
points. -/
theorem mixedFix_unfold (hC : Mono C) (a : A) :
    mixedFix F C a ⊣⊢ lfp (fun V a => iprop(F V a ∨ C (mixedFix F C) a)) a :=
  gfp_unfold (mixedFix_mono hC) a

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
    (hCt : Mono Ct) (hJt : Mono Jt) (hFh : Mono Fh)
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
    (fun a => (sep_mono_right (((mixedFix_unfold hCJ a).1).trans (key a))).trans
      wand_elim_right) a

/-! ## An interface operation in the inductive part

In `mixedFix_link` an interface operation ends at a machine named point (`hJ`). It may instead
hand control to a *stored inductive segment*: finitely many thread steps, without interface
operations, that end at a thread named point. Such a segment links by induction alone
(`lfp_seg_link`), so an operation implemented by a machine step followed by a stored segment
satisfies `hJ` with no named point at the operation: a switch can sit in the inductive part,
provided the continuation it resumes was parked at this type. -/

/-- An inductive segment without interface operations links by induction: finitely many thread
steps that end at a thread named point with its continuation in `W` are, with `R`, finitely many
machine steps that end at a machine named point with its continuation in `R ∗ W`. -/
theorem lfp_seg_link {Ft Ct Fh Ch : (A → PROP) → A → PROP} {R : PROP} (hFh : Mono Fh)
    (hF : ∀ V a, R ∗ Ft V a ⊢ Fh (fun a => iprop(R ∗ V a)) a)
    (hC : ∀ W a, R ∗ Ct W a ⊢ Ch (fun a => iprop(R ∗ W a)) a) (W : A → PROP) (a : A) :
    R ∗ lfp (fun V a => iprop(Ft V a ∨ Ct W a)) a ⊢
      lfp (fun V a => iprop(Fh V a ∨ Ch (fun a => iprop(R ∗ W a)) a)) a := by
  have hL : Mono (fun V (a : A) => iprop(Fh V a ∨ Ch (fun a => iprop(R ∗ W a)) a)) :=
    fun _ _ h a => or_mono (hFh h a) .rfl
  have key : ∀ a, lfp (fun V a => iprop(Ft V a ∨ Ct W a)) a ⊢
      iprop(R -∗ lfp (fun V a => iprop(Fh V a ∨ Ch (fun a => iprop(R ∗ W a)) a)) a) :=
    lfp_ind fun a => or_elim
      (wand_intro_left <| (hF _ a).trans <|
        (hFh (fun _ => wand_elim_right) a).trans (or_intro_l.trans (lfp_fold hL a)))
      (wand_intro_left <| (hC _ a).trans (or_intro_r.trans (lfp_fold hL a)))
  exact (sep_mono_right (key a)).trans wand_elim_right

/-- Linking with the interface operation in the inductive part: as `mixedFix_link`, but an
interface operation is implemented by one machine step into, with `R`, a thread-level inductive
segment without interface operations (`hJ`), for instance a continuation taken out of an
invariant where it was parked at that type. No named point is passed at the operation. -/
theorem mixedFix_link_seg {Ft Ct Jt Fh Ch : (A → PROP) → A → PROP} {R : PROP}
    (hCt : Mono Ct) (hJt : Mono Jt) (hFh : Mono Fh)
    (hF : ∀ V a, R ∗ Ft V a ⊢ Fh (fun a => iprop(R ∗ V a)) a)
    (hC : ∀ W a, R ∗ Ct W a ⊢ Ch (fun a => iprop(R ∗ W a)) a)
    (hJ : ∀ a, R ∗ Jt (mixedFix Ft fun W a => iprop(Ct W a ∨ Jt W a)) a ⊢
      Fh (fun a => iprop(R ∗ lfp (fun V a => iprop(Ft V a ∨
        Ct (mixedFix Ft fun W a => iprop(Ct W a ∨ Jt W a)) a)) a)) a)
    (a : A) :
    R ∗ mixedFix Ft (fun W a => iprop(Ct W a ∨ Jt W a)) a ⊢ mixedFix Fh Ch a :=
  mixedFix_link hCt hJt hFh hF hC (fun a => (hJ a).trans <|
    (hFh (fun a => lfp_seg_link hFh hF hC _ a) a).trans <| or_intro_l.trans <|
      lfp_fold (F := fun V a => iprop(Fh V a ∨
        Ch (fun a => iprop(R ∗ mixedFix Ft (fun W a => iprop(Ct W a ∨ Jt W a)) a)) a))
        (fun _ _ h a => or_mono (hFh h a) .rfl) a) a

/-! ## An interface as a base hypothesis

An interface need not be built into the step operator. Take a judgment with a *base
hypothesis*, a family at which a proof may stop, and let the hypothesis be the interface applied
to a family `W`: `gfp fun V => G V W`, with `V` for the steps and `W` for the continuations of
the interface operations. Closing it by an outer greatest fixed point in `W` gives the greatest
fixed point of the diagonal, which is the judgment with the interface built in. -/

/-- Nested greatest fixed points of an operator monotone in both arguments are the greatest
fixed point of its diagonal. -/
theorem gfp_gfp_diag {G : (A → PROP) → (A → PROP) → A → PROP}
    (hG : ∀ {V V' W W'}, (∀ a, V a ⊢ V' a) → (∀ a, W a ⊢ W' a) → ∀ a, G V W a ⊢ G V' W' a)
    (a : A) : gfp (fun W => gfp fun V => G V W) a ⊣⊢ gfp (fun X => G X X) a := by
  have hin : ∀ W, Mono (fun V => G V W) := fun W _ _ h a => hG h (fun _ => .rfl) a
  have hout : Mono (fun W => gfp fun V => G V W) := fun W W' h a =>
    gfp_mono (F := fun V => G V W) (G := fun V => G V W') (fun X a => hG (fun _ => .rfl) h a) a
  have hdiag : Mono (fun X => G X X) := fun _ _ h a => hG h h a
  refine ⟨gfp_coind (fun a => ?_) a, gfp_coind (fun a => ?_) a⟩
  · exact ((gfp_unfold_1 hout a).trans (gfp_unfold_1 (hin _) a)).trans
      (hG (fun a => gfp_fold hout a) (fun _ => .rfl) a)
  · exact gfp_coind (F := fun V => G V (gfp fun X => G X X))
      (fun a => gfp_unfold_1 hdiag a) a

end NoStepIndex

/-! ## Fitting at a rank

In the tower, a mixed fixed point fits at a rank `r` at the good indices when both of its
operators preserve fitting there (`fits_mixedFix_of`, from the fixed-point lemmas of
`NoStepIndex/Model/Tower/FitsFix.lean`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {r : I}
  {A : Type _}

/-- The mixed fixed point (inductive in the step operator `Fs`, coinductive in the operator `Cn`
of named points) fits at `r` at every good index, if both operators preserve fitting at `r` on
the good indices. -/
theorem fits_mixedFix_of {Fs Cn : (A → IProp I B GF) → (A → IProp I B GF)} (G : A → Prop)
    (hFm : Mono Fs) (hCm : Mono Cn)
    (hF : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (Fs X a))
    (hC : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (Cn X a)) {a : A}
    (ha : G a) : Fits r (mixedFix Fs Cn a) :=
  fits_gfp_of G (mixedFix_mono hCm)
    (fun W hW _ ha => fits_lfp_of (F := fun V a => iprop(Fs V a ∨ Cn W a)) G
      (fun _ _ h a => or_mono (hFm h a) .rfl)
      (fun V hV a ha => (hF V hV a ha).or (hC W hW a ha)) ha) ha

end

end NoStepIndex

end

end

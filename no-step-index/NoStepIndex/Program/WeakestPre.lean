import NoStepIndex.Program.Core
import NoStepIndex.Fixpoint.Linking

/-! # Weakest preconditions with an interface, and linking

In the tower an invariant of rank `b` stores only propositions that fit at `b`. A weakest
precondition over the cut at `b` fits at `b` (`fits_cwp`), so it can be stored at rank `b`; but
it cannot open the invariant it is stored in. A context switch needs exactly that: the parked
thread's continuation is stored, and the resumed code switches again through the same store.

This file adds a weakest precondition *with an interface* `J`, an operator supplied by the client
and monotone in the family of continuations: `J W a` reads "the configuration `a` is at an
operation of the interface, its precondition holds, and its continuations are in `W`". The step
functional `wpStep S d J` is that of `cwp` with the disjunct `J W` added, under a masked update
with an unchanged mask; `wp S d J` is its greatest fixed point (`wp_unfold`, `wp_coind`), and
the parameterized form `pwp S d J X`, with the coinduction hypothesis `X` available wherever
the functional continues, also inside `J`, is to `wp` what `cpwp` is to `cwp` (`wp_pcoind`). A
plain `cwp` is an `wp` for every interface (`cwp_wp`, `cpwp_pwp`), and with the empty interface
the two coincide (`wp_false`).

The code is verified against the interface over a small domain `S`, for instance the cut at `b`,
where `wp` fits (`fits_wp`, in `NoStepIndex/Tower/Cut.lean`) and can be stored at rank `b`.
The *linking theorem* `cwp_of_wp` turns `wp` over `S` into a plain `cwp` over the larger domain
`S ∪ T`, given the persistent handles `R` of the invariants named in `T` and an implementation of
every interface operation by real steps over `S ∪ T` (`hlink`), which may open those invariants
and may end in the linked family `linked S d J T R` (an `wp` at a mask `E`, with the handles, at
the mask `E ∪ T`), in particular in a continuation it took out of an invariant. The ordinary
steps are linked by `wpPre_linked`, which an implementation of the form "a ghost update with the
invariants of `T`, then an ordinary step" also uses. Nothing in `cwp` or in adequacy changes.

The interface need not be built into the step functional. A weakest precondition with a *base
hypothesis* `r`, a family at which a proof may stop (`bwp`), taken at the hypothesis `J W` and
closed by an outer greatest fixed point in `W`, is `wp` (`wp_iff_gfp_bwp`). A logic whose
weakest precondition already has such a hypothesis gets the interface by that definition. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## The step functional with an interface -/

/-- The step functional of the weakest precondition with the interface `J`, over the domain `S`
at the decoder `d`: after a masked update with an unchanged mask, either an ordinary step of the
step functional `wpPre S d` into the family `W`, or an operation of the interface, `J W`, whose
continuations are in `W`. -/
def wpStep (S : NSet Nm) (d : K → PROP)
    (J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))

/-- The weakest precondition with the interface `J`, over the domain `S` at the decoder `d`: the
greatest fixed point of the step functional with the interface. -/
def wp (S : NSet Nm) (d : K → PROP)
    (J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP)
    (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  gfp (wpStep S d J) (E, e, Φ)

/-- The parameterized weakest precondition with the interface `J`, with the coinduction
hypothesis `X`: the greatest fixed point of the step functional with the interface in which every
continuation, of a step or of an interface operation, may be in `X` instead. -/
def pwp (S : NSet Nm) (d : K → PROP)
    (J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP)
    (X : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  gfp (fun W => wpStep S d J fun a => iprop(X a ∨ W a)) (E, e, Φ)

variable {S : NSet Nm} {d : K → PROP}
  {J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP}

section wp

variable {W X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {v : Val}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The step functional with an interface, at a configuration. -/
theorem wpStep_eq :
    wpStep S d J W (E, e, Φ) = fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) :=
  rfl

omit [BIAffine PROP] in
/-- The step functional with a monotone interface is monotone. -/
theorem wpStep_mono (hJ : Mono J) : Mono (wpStep (Expr := Expr) S d J) := by
  rintro X Y h ⟨E, e, Φ⟩
  exact fupd_mono (or_mono (wpPre_mono h _) (hJ h _))

omit [BIAffine PROP] in
/-- `wp` is a fixed point of the step functional with the interface. -/
theorem wp_unfold (hJ : Mono J) :
    wp S d J E e Φ ⊣⊢ wpStep S d J (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) :=
  gfp_unfold (wpStep_mono hJ) _

omit [BIAffine PROP] in
/-- Coinduction: a family that is a post-fixed point of the step functional with the interface is
below `wp`. -/
theorem wp_coind (h : ∀ a, X a ⊢ wpStep S d J X a) : X (E, e, Φ) ⊢ wp S d J E e Φ :=
  gfp_coind h _

omit [BIAffine PROP] in
/-- Strong coinduction: the candidate may fall back on `wp` itself. -/
theorem wp_coind_strong (hJ : Mono J)
    (h : ∀ a, X a ⊢ wpStep S d J (fun a => iprop(X a ∨ wp S d J a.1 a.2.1 a.2.2)) a) :
    X (E, e, Φ) ⊢ wp S d J E e Φ :=
  gfp_coind_strong (wpStep_mono hJ) h _

omit [BIAffine PROP] in
/-- An ordinary step into `wp` is in `wp`. -/
theorem wpPre_wp (hJ : Mono J) :
    wpPre S d (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ wp S d J E e Φ :=
  (or_intro_l.trans fupd_intro).trans (wp_unfold hJ).2

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `wp` is in `wp`. -/
theorem iface_wp (hJ : Mono J) :
    J (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ wp S d J E e Φ :=
  (or_intro_r.trans fupd_intro).trans (wp_unfold hJ).2

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed by `wp`. -/
theorem fupd_wp (hJ : Mono J) : fupd S d E E (wp S d J E e Φ) ⊢ wp S d J E e Φ :=
  ((fupd_mono (wp_unfold hJ).1).trans fupd_trans).trans (wp_unfold hJ).2

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update satisfies `wp`. -/
theorem wp_value_fupd (hJ : Mono J) : fupd S d E E (Φ v) ⊢ wp S d J E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans (wpPre_wp hJ)

omit [BIAffine PROP] in
/-- A value satisfies `wp` of a postcondition that holds of it. -/
theorem wp_value (hJ : Mono J) : Φ v ⊢ wp S d J E (ofVal v : Expr) Φ :=
  fupd_intro.trans (wp_value_fupd hJ)

omit [BIAffine PROP] in
/-- A plain weakest precondition is a weakest precondition with any interface. -/
theorem cwp_wp : cwp S d E e Φ ⊢ wp S d J E e Φ :=
  wp_coind (X := fun a => cwp S d a.1 a.2.1 a.2.2) fun ⟨_, _, _⟩ =>
    cwp_unfold.1.trans (or_intro_l.trans fupd_intro)

omit [BIAffine PROP] in
/-- Monotonicity in the interface: an interface that entails another, pointwise, gives a
weaker weakest precondition. -/
theorem wp_mono_iface (hJ : Mono J)
    {J' : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ W a, J W a ⊢ J' W a) : wp S d J E e Φ ⊢ wp S d J' E e Φ :=
  gfp_mono (wpStep_mono hJ) (fun W ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (h W _))) _

/-- With the empty interface, the weakest precondition with an interface is the plain one. -/
theorem wp_false : wp S d (fun _ _ => iprop(False)) E e Φ ⊣⊢ cwp S d E e Φ := by
  have hF : Mono (fun (_ : NSet Nm × Expr × (Val → PROP) → PROP)
      (_ : NSet Nm × Expr × (Val → PROP)) => iprop(False : PROP)) := fun _ _ _ _ => .rfl
  refine ⟨?_, cwp_wp⟩
  exact cwp_coind (X := fun a => wp S d (fun _ _ => iprop(False)) a.1 a.2.1 a.2.2)
    fun ⟨_, _, _⟩ => (wp_unfold hF).1.trans
      ((fupd_mono (or_elim .rfl false_elim)).trans fupd_wpPre)

end wp

/-! ## Parameterized coinduction with an interface -/

section pwp

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {v : Val}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The operator of `pwp` is monotone. -/
theorem ipwpPre_mono (hJ : Mono J) :
    Mono (fun W => wpStep (Expr := Expr) S d J fun a => iprop(X a ∨ W a)) :=
  fun _ _ h => wpStep_mono hJ fun a => or_mono .rfl (h a)

omit [BIAffine PROP] in
/-- `pwp` is a fixed point of its operator: a step or an interface operation whose continuations
are in `X` or in `pwp`. -/
theorem pwp_unfold (hJ : Mono J) :
    pwp S d J X E e Φ ⊣⊢
      wpStep S d J (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) :=
  gfp_unfold (ipwpPre_mono hJ) _

omit [BIAffine PROP] in
/-- Coinduction for `pwp`, in the strong form: a family `Y` whose configurations continue into
`X`, `Y` or `pwp` is below `pwp`. -/
theorem pwp_coind (hJ : Mono J) {Y : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, Y a ⊢
      wpStep S d J (fun a => iprop(X a ∨ (Y a ∨ pwp S d J X a.1 a.2.1 a.2.2))) a) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  gfp_coind_strong (ipwpPre_mono hJ) h _

omit [BIAffine PROP] in
/-- Accumulation: if every configuration of `X` satisfies `pwp S d J X`, every configuration of
`X` satisfies `wp`. -/
theorem wp_pcoind (hJ : Mono J) (h : ∀ a, X a ⊢ pwp S d J X a.1 a.2.1 a.2.2) :
    X (E, e, Φ) ⊢ wp S d J E e Φ :=
  or_intro_l.trans <| wp_coind (X := fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2))
    fun a => or_elim ((h a).trans (pwp_unfold hJ).1) (pwp_unfold hJ).1

omit [BIAffine PROP] in
/-- `wp` is a parameterized weakest precondition with the same interface for every
hypothesis `X`. -/
theorem wp_pwp (hJ : Mono J) : wp S d J E e Φ ⊢ pwp S d J X E e Φ :=
  gfp_mono (wpStep_mono hJ) (fun _ a => wpStep_mono hJ (fun _ => or_intro_r) a) _

omit [BIAffine PROP] in
/-- `pwp` with `wp` itself as the coinduction hypothesis is `wp`. -/
theorem pwp_wp (hJ : Mono J) :
    pwp S d J (fun a => wp S d J a.1 a.2.1 a.2.2) E e Φ ⊢ wp S d J E e Φ :=
  wp_coind_strong hJ
    (X := fun a => pwp S d J (fun a => wp S d J a.1 a.2.1 a.2.2) a.1 a.2.1 a.2.2)
    (fun ⟨_, _, _⟩ => (pwp_unfold hJ).1.trans (wpStep_mono hJ (fun _ => or_symm) _))

omit [BIAffine PROP] in
/-- A plain parameterized weakest precondition is one with any interface. -/
theorem cpwp_pwp : cpwp S d X E e Φ ⊢ pwp S d J X E e Φ :=
  gfp_mono cpwpPre_mono (fun _ ⟨_, _, _⟩ => or_intro_l.trans fupd_intro) _

omit [BIAffine PROP] in
/-- An ordinary step into `X` or `pwp` is in `pwp`. -/
theorem wpPre_pwp (hJ : Mono J) :
    wpPre S d (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢
      pwp S d J X E e Φ :=
  (or_intro_l.trans fupd_intro).trans (pwp_unfold hJ).2

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `X` or `pwp` is in `pwp`. -/
theorem iface_pwp (hJ : Mono J) :
    J (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (or_intro_r.trans fupd_intro).trans (pwp_unfold hJ).2

omit [BIAffine PROP] in
/-- An ordinary step into the coinduction hypothesis `X` is in `pwp`. -/
theorem wpPre_pwp_coind (hJ : Mono J) : wpPre S d X (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (wpPre_mono (fun _ => or_intro_l) _).trans (wpPre_pwp hJ)

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in the coinduction hypothesis `X` is
in `pwp`. -/
theorem iface_pwp_coind (hJ : Mono J) : J X (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (hJ (fun _ => or_intro_l) _).trans (iface_pwp hJ)

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed by `pwp`. -/
theorem fupd_pwp (hJ : Mono J) : fupd S d E E (pwp S d J X E e Φ) ⊢ pwp S d J X E e Φ :=
  ((fupd_mono (pwp_unfold hJ).1).trans fupd_trans).trans (pwp_unfold hJ).2

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update satisfies `pwp`. -/
theorem pwp_value_fupd (hJ : Mono J) :
    fupd S d E E (Φ v) ⊢ pwp S d J X E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans (wpPre_pwp hJ)

omit [BIAffine PROP] in
/-- A value satisfies `pwp` of a postcondition that holds of it. -/
theorem pwp_value (hJ : Mono J) : Φ v ⊢ pwp S d J X E (ofVal v : Expr) Φ :=
  fupd_intro.trans (pwp_value_fupd hJ)

end pwp

/-! ## Linking an interface to its implementation over a larger domain -/

section linking

variable {T : NSet Nm} {R : PROP} {E E' : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- The linked family, the coinduction hypothesis of linking: a configuration whose mask is
`E ∪ T`, for a mask `E` disjoint from the added names `T`, with the handles `R` of the
invariants named in `T` and the weakest precondition with the interface over `S` at the mask
`E`. -/
def linked (S : NSet Nm) (d : K → PROP)
    (J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP)
    (T : NSet Nm) (R : PROP) : NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(∃ E, ⌜a.1 = NSet.union E T ∧ NSet.Disjoint E T⌝ ∗ R ∗ wp S d J E a.2.1 a.2.2)

omit [BIAffine PROP] in
/-- The linked family at a configuration. -/
theorem linked_eq : linked S d J T R (E', e, Φ) =
    iprop(∃ E, ⌜E' = NSet.union E T ∧ NSet.Disjoint E T⌝ ∗ R ∗ wp S d J E e Φ) :=
  rfl

omit [BIAffine PROP] in
/-- The handles and a weakest precondition with the interface at a mask `E` disjoint from `T`
are in the linked family at the mask `E ∪ T`. -/
theorem linked_intro (hE : NSet.Disjoint E T) :
    R ∗ wp S d J E e Φ ⊢ linked S d J T R (NSet.union E T, e, Φ) := by
  rw [linked_eq]
  iintro ⟨HR, H⟩
  iexists E
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  isplitl [HR]
  · iexact HR
  · iexact H

omit [BIUpdate PROP] in
/-- A persistent proposition distributes over a big separating conjunction. -/
theorem sep_bigSepL_of_persistent [Persistent R] {A : Type _} {l : List A} {Ψ : A → PROP} :
    R ∗ ([∗list] x ∈ l, Ψ x) ⊢ [∗list] x ∈ l, iprop(R ∗ Ψ x) :=
  (sep_mono_left (intuitionistically_of_intuitionistic.2.trans
    (bigSepL_intro fun _ _ _ => intuitionistically_elim))).trans bigSepL_sep_eqv.2

/-- The step case of linking: an ordinary step over `S` into weakest preconditions with the
interface, with the handles, is a parameterized weakest precondition over `S ∪ T` with the linked
family as its hypothesis, at the mask `E ∪ T`. The reduct and every forked thread receive the
handles; forked threads go from the mask `S` to the mask `S ∪ T`. -/
theorem wpPre_linked [Persistent R] (hST : NSet.Disjoint S T) (hE : NSet.Disjoint E T) :
    R ∗ wpPre S d (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      cpwp (NSet.union S T) d (linked S d J T R) (NSet.union E T) e Φ := by
  refine Entails.trans ?_ (wpPre_cpwp_coind (S := NSet.union S T) (X := linked S d J T R))
  have hforks : ∀ efs : List Expr, R ∗ ([∗list] ef ∈ efs, wp S d J S ef forkPost) ⊢
      [∗list] ef ∈ efs, linked S d J T R (NSet.union S T, ef, forkPost) := fun _ =>
    sep_bigSepL_of_persistent.trans (bigSepL_mono fun _ => linked_intro hST)
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    iintro ⟨-, H⟩
    iapply fupd_lift (T := T) hST hE
    iexact H
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    iintro ⟨#HR, H⟩ %σ HSI
    ihave H := H $$ HSI
    imod fupd_lift_eq (T := T) hST hE rfl (NSet.empty_union T) $$ H with ⟨%hred, H⟩
    imod fupd_mask_subseteq (S := NSet.union S T) (d := d) (NSet.empty_subset T) with Hclose
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod Hclose
    ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
    imod fupd_lift_eq (T := T) hST (NSet.disjoint_empty_left T) (NSet.empty_union T) rfl $$ H
      with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · iapply linked_intro hE
      isplitr
      · iexact HR
      · iexact H
    · iapply hforks
      isplitr
      · iexact HR
      · iexact Hefs

/-- Linking: a weakest precondition with the interface `J` over the domain `S`, with the handles
`R` of the invariants named in a disjoint set `T`, is a plain weakest precondition over `S ∪ T`
at the mask `E ∪ T`, provided every operation of the interface is implemented over `S ∪ T` by a
parameterized weakest precondition whose coinduction hypothesis is the linked family
(`hlink`). The implementation may open the invariants named in `T`, for instance to store a
continuation in `W` and to resume a stored one. -/
theorem cwp_of_wp [Persistent R] (hJ : Mono J) (hST : NSet.Disjoint S T)
    (hlink : ∀ E e Φ, NSet.Disjoint E T →
      R ∗ J (fun a => wp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        cpwp (NSet.union S T) d (linked S d J T R) (NSet.union E T) e Φ)
    (hE : NSet.Disjoint E T) :
    R ∗ wp S d J E e Φ ⊢ cwp (NSet.union S T) d (NSet.union E T) e Φ := by
  have key : ∀ E e Φ, NSet.Disjoint E T → R ∗ wp S d J E e Φ ⊢
      cpwp (NSet.union S T) d (linked S d J T R) (NSet.union E T) e Φ := fun E e Φ hE =>
    (sep_mono_right ((wp_unfold hJ).1.trans (fupd_lift (T := T) hST hE))).trans <|
      fupd_frame_left.trans <| (fupd_mono <| sep_or_left.1.trans <|
        or_elim (wpPre_linked hST hE) (hlink E e Φ hE)).trans fupd_cpwp
  refine (linked_intro hE).trans (cwp_pcoind (X := linked S d J T R) ?_)
  rintro ⟨E', e, Φ⟩
  rw [linked_eq]
  iintro ⟨%E, %hE', H⟩
  obtain ⟨rfl, hE⟩ := hE'
  iapply key E e Φ hE
  iexact H

end linking

/-! ## The coinduction hypothesis of `pwp`: monotonicity and accumulation -/

section ipwpHyp

variable {X Y : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- `pwp` is monotone in its coinduction hypothesis. -/
theorem pwp_mono_hyp (hJ : Mono J) (h : ∀ a, X a ⊢ Y a) :
    pwp S d J X E e Φ ⊢ pwp S d J Y E e Φ :=
  gfp_mono (ipwpPre_mono hJ) (fun _ a => wpStep_mono hJ (fun a' => or_mono (h a') .rfl) a) _

omit [BIAffine PROP] in
/-- Accumulation into the hypothesis: a family `Y` each of whose configurations satisfies `pwp`
with the hypothesis `X` joined with `Y` satisfies `pwp` with the hypothesis `X`. A loop inside
a proof by `pwp` with hypothesis `X` is proved by taking its loop head as `Y`. -/
theorem pwp_acc (hJ : Mono J)
    (h : ∀ a, Y a ⊢ pwp S d J (fun a => iprop(X a ∨ Y a)) a.1 a.2.1 a.2.2) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (h (E, e, Φ)).trans <|
    pwp_coind hJ (Y := fun a => pwp S d J (fun a => iprop(X a ∨ Y a)) a.1 a.2.1 a.2.2)
      fun ⟨_, _, _⟩ => (pwp_unfold hJ).1.trans <| wpStep_mono hJ (fun a' =>
        or_elim (or_elim or_intro_l ((h a').trans (or_intro_l.trans or_intro_r)))
          (or_intro_l.trans or_intro_r)) _

end ipwpHyp

/-! ## The interface as a base hypothesis -/

section base

variable {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- The weakest precondition with a *base hypothesis* `r`, a family at which a proof may stop:
the greatest fixed point of the step functional of `cwp` with the disjunct `r`. -/
def bwp (S : NSet Nm) (d : K → PROP) (r : NSet Nm × Expr × (Val → PROP) → PROP)
    (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  gfp (wpStep S d fun _ => r) (E, e, Φ)

omit [BIAffine PROP] in
/-- The interface as a base hypothesis: `wp` is the greatest fixed point, in the family `W` of
the continuations of the interface operations, of the weakest precondition with the base
hypothesis `J W`. -/
theorem wp_iff_gfp_bwp (hJ : Mono J) :
    wp S d J E e Φ ⊣⊢ gfp (fun W a => bwp S d (J W) a.1 a.2.1 a.2.2) (E, e, Φ) := by
  have h := gfp_gfp_diag (G := fun V W => wpStep (Expr := Expr) S d (fun _ => J W) V)
    (fun {V V' W W'} hV hW a => by
      obtain ⟨E, e, Φ⟩ := a
      exact fupd_mono (or_mono (wpPre_mono hV _) (hJ hW _))) (E, e, Φ)
  have e1 : (fun X => wpStep (Expr := Expr) S d (fun _ => J X) X) = wpStep S d J := by
    funext X ⟨E, e, Φ⟩; rfl
  rw [e1] at h
  exact h.symm

end base

end NoStepIndex

import NoStepIndex.Program.WeakestPre
import NoStepIndex.Fixpoint.Linking

/-! # Weakest preconditions with an interface, and linking

In the tower an invariant of rank `b` stores only propositions that fit at `b`. A weakest
precondition over the cut at `b` fits at `b` (`fits_wp`), so it can be stored at rank `b`; but
it cannot open the invariant it is stored in. A context switch needs exactly that: the parked
thread's continuation is stored, and the resumed code switches again through the same store.

This file adds a weakest precondition *with an interface* `J`, an operator supplied by the client
and monotone in the family of continuations: `J W a` reads "the configuration `a` is at an
operation of the interface, its precondition holds, and its continuations are in `W`". The step
functional `iwpPre S d J` is that of `wp` with the disjunct `J W` added, under a masked update
with an unchanged mask; `iwp S d J` is its greatest fixed point (`iwp_unfold`, `iwp_coind`), and
the parameterized form `ipwp S d J X`, with the coinduction hypothesis `X` available wherever
the functional continues, also inside `J`, is to `iwp` what `pwp` is to `wp` (`iwp_pcoind`). A
plain `wp` is an `iwp` for every interface (`wp_iwp`, `pwp_ipwp`), and with the empty interface
the two coincide (`iwp_false`).

The code is verified against the interface over a small domain `S`, for instance the cut at `b`,
where `iwp` fits (`fits_iwp`, in `NoStepIndex/Tower/Cut.lean`) and can be stored at rank `b`.
The *linking theorem* `wp_of_iwp` turns `iwp` over `S` into a plain `wp` over the larger domain
`S ∪ T`, given the persistent handles `R` of the invariants named in `T` and an implementation of
every interface operation by real steps over `S ∪ T` (`hlink`), which may open those invariants
and may end in the linked family `linked S d J T R` (an `iwp` at a mask `E`, with the handles, at
the mask `E ∪ T`), in particular in a continuation it took out of an invariant. The ordinary
steps are linked by `wpPre_linked`, which an implementation of the form "a ghost update with the
invariants of `T`, then an ordinary step" also uses. Nothing in `wp` or in adequacy changes.

The interface need not be built into the step functional. A weakest precondition with a *base
hypothesis* `r`, a family at which a proof may stop (`bwp`), taken at the hypothesis `J W` and
closed by an outer greatest fixed point in `W`, is `iwp` (`iwp_iff_gfp_bwp`). A logic whose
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
def iwpPre (S : NSet Nm) (d : K → PROP)
    (J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))

/-- The weakest precondition with the interface `J`, over the domain `S` at the decoder `d`: the
greatest fixed point of the step functional with the interface. -/
def iwp (S : NSet Nm) (d : K → PROP)
    (J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP)
    (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  gfp (iwpPre S d J) (E, e, Φ)

/-- The parameterized weakest precondition with the interface `J`, with the coinduction
hypothesis `X`: the greatest fixed point of the step functional with the interface in which every
continuation, of a step or of an interface operation, may be in `X` instead. -/
def ipwp (S : NSet Nm) (d : K → PROP)
    (J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP)
    (X : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  gfp (fun W => iwpPre S d J fun a => iprop(X a ∨ W a)) (E, e, Φ)

variable {S : NSet Nm} {d : K → PROP}
  {J : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP}

section iwp

variable {W X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {v : Val}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The step functional with an interface, at a configuration. -/
theorem iwpPre_eq :
    iwpPre S d J W (E, e, Φ) = fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) :=
  rfl

omit [BIAffine PROP] in
/-- The step functional with a monotone interface is monotone. -/
theorem iwpPre_mono (hJ : Mono J) : Mono (iwpPre (Expr := Expr) S d J) := by
  rintro X Y h ⟨E, e, Φ⟩
  exact fupd_mono (or_mono (wpPre_mono h _) (hJ h _))

omit [BIAffine PROP] in
/-- `iwp` is a fixed point of the step functional with the interface. -/
theorem iwp_unfold (hJ : Mono J) :
    iwp S d J E e Φ ⊣⊢ iwpPre S d J (fun a => iwp S d J a.1 a.2.1 a.2.2) (E, e, Φ) :=
  gfp_unfold (iwpPre_mono hJ) _

omit [BIAffine PROP] in
/-- Coinduction: a family that is a post-fixed point of the step functional with the interface is
below `iwp`. -/
theorem iwp_coind (h : ∀ a, X a ⊢ iwpPre S d J X a) : X (E, e, Φ) ⊢ iwp S d J E e Φ :=
  gfp_coind h _

omit [BIAffine PROP] in
/-- Strong coinduction: the candidate may fall back on `iwp` itself. -/
theorem iwp_coind_strong (hJ : Mono J)
    (h : ∀ a, X a ⊢ iwpPre S d J (fun a => iprop(X a ∨ iwp S d J a.1 a.2.1 a.2.2)) a) :
    X (E, e, Φ) ⊢ iwp S d J E e Φ :=
  gfp_coind_strong (iwpPre_mono hJ) h _

omit [BIAffine PROP] in
/-- An ordinary step into `iwp` is in `iwp`. -/
theorem wpPre_iwp (hJ : Mono J) :
    wpPre S d (fun a => iwp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ iwp S d J E e Φ :=
  (or_intro_l.trans fupd_intro).trans (iwp_unfold hJ).2

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `iwp` is in `iwp`. -/
theorem iface_iwp (hJ : Mono J) :
    J (fun a => iwp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ iwp S d J E e Φ :=
  (or_intro_r.trans fupd_intro).trans (iwp_unfold hJ).2

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed by `iwp`. -/
theorem fupd_iwp (hJ : Mono J) : fupd S d E E (iwp S d J E e Φ) ⊢ iwp S d J E e Φ :=
  ((fupd_mono (iwp_unfold hJ).1).trans fupd_trans).trans (iwp_unfold hJ).2

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update satisfies `iwp`. -/
theorem iwp_value_fupd (hJ : Mono J) : fupd S d E E (Φ v) ⊢ iwp S d J E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans (wpPre_iwp hJ)

omit [BIAffine PROP] in
/-- A value satisfies `iwp` of a postcondition that holds of it. -/
theorem iwp_value (hJ : Mono J) : Φ v ⊢ iwp S d J E (ofVal v : Expr) Φ :=
  fupd_intro.trans (iwp_value_fupd hJ)

omit [BIAffine PROP] in
/-- A plain weakest precondition is a weakest precondition with any interface. -/
theorem wp_iwp : wp S d E e Φ ⊢ iwp S d J E e Φ :=
  iwp_coind (X := fun a => wp S d a.1 a.2.1 a.2.2) fun ⟨_, _, _⟩ =>
    wp_unfold.1.trans (or_intro_l.trans fupd_intro)

omit [BIAffine PROP] in
/-- Monotonicity in the interface: an interface that entails another, pointwise, gives a
weaker weakest precondition. -/
theorem iwp_mono_iface (hJ : Mono J)
    {J' : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ W a, J W a ⊢ J' W a) : iwp S d J E e Φ ⊢ iwp S d J' E e Φ :=
  gfp_mono (iwpPre_mono hJ) (fun W ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (h W _))) _

/-- With the empty interface, the weakest precondition with an interface is the plain one. -/
theorem iwp_false : iwp S d (fun _ _ => iprop(False)) E e Φ ⊣⊢ wp S d E e Φ := by
  have hF : Mono (fun (_ : NSet Nm × Expr × (Val → PROP) → PROP)
      (_ : NSet Nm × Expr × (Val → PROP)) => iprop(False : PROP)) := fun _ _ _ _ => .rfl
  refine ⟨?_, wp_iwp⟩
  exact wp_coind (X := fun a => iwp S d (fun _ _ => iprop(False)) a.1 a.2.1 a.2.2)
    fun ⟨_, _, _⟩ => (iwp_unfold hF).1.trans
      ((fupd_mono (or_elim .rfl false_elim)).trans fupd_wpPre)

end iwp

/-! ## Parameterized coinduction with an interface -/

section ipwp

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {v : Val}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The operator of `ipwp` is monotone. -/
theorem ipwpPre_mono (hJ : Mono J) :
    Mono (fun W => iwpPre (Expr := Expr) S d J fun a => iprop(X a ∨ W a)) :=
  fun _ _ h => iwpPre_mono hJ fun a => or_mono .rfl (h a)

omit [BIAffine PROP] in
/-- `ipwp` is a fixed point of its operator: a step or an interface operation whose continuations
are in `X` or in `ipwp`. -/
theorem ipwp_unfold (hJ : Mono J) :
    ipwp S d J X E e Φ ⊣⊢
      iwpPre S d J (fun a => iprop(X a ∨ ipwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) :=
  gfp_unfold (ipwpPre_mono hJ) _

omit [BIAffine PROP] in
/-- Coinduction for `ipwp`, in the strong form: a family `Y` whose configurations continue into
`X`, `Y` or `ipwp` is below `ipwp`. -/
theorem ipwp_coind (hJ : Mono J) {Y : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, Y a ⊢
      iwpPre S d J (fun a => iprop(X a ∨ (Y a ∨ ipwp S d J X a.1 a.2.1 a.2.2))) a) :
    Y (E, e, Φ) ⊢ ipwp S d J X E e Φ :=
  gfp_coind_strong (ipwpPre_mono hJ) h _

omit [BIAffine PROP] in
/-- Accumulation: if every configuration of `X` satisfies `ipwp S d J X`, every configuration of
`X` satisfies `iwp`. -/
theorem iwp_pcoind (hJ : Mono J) (h : ∀ a, X a ⊢ ipwp S d J X a.1 a.2.1 a.2.2) :
    X (E, e, Φ) ⊢ iwp S d J E e Φ :=
  or_intro_l.trans <| iwp_coind (X := fun a => iprop(X a ∨ ipwp S d J X a.1 a.2.1 a.2.2))
    fun a => or_elim ((h a).trans (ipwp_unfold hJ).1) (ipwp_unfold hJ).1

omit [BIAffine PROP] in
/-- `iwp` is a parameterized weakest precondition with the same interface for every
hypothesis `X`. -/
theorem iwp_ipwp (hJ : Mono J) : iwp S d J E e Φ ⊢ ipwp S d J X E e Φ :=
  gfp_mono (iwpPre_mono hJ) (fun _ a => iwpPre_mono hJ (fun _ => or_intro_r) a) _

omit [BIAffine PROP] in
/-- `ipwp` with `iwp` itself as the coinduction hypothesis is `iwp`. -/
theorem ipwp_iwp (hJ : Mono J) :
    ipwp S d J (fun a => iwp S d J a.1 a.2.1 a.2.2) E e Φ ⊢ iwp S d J E e Φ :=
  iwp_coind_strong hJ
    (X := fun a => ipwp S d J (fun a => iwp S d J a.1 a.2.1 a.2.2) a.1 a.2.1 a.2.2)
    (fun ⟨_, _, _⟩ => (ipwp_unfold hJ).1.trans (iwpPre_mono hJ (fun _ => or_symm) _))

omit [BIAffine PROP] in
/-- A plain parameterized weakest precondition is one with any interface. -/
theorem pwp_ipwp : pwp S d X E e Φ ⊢ ipwp S d J X E e Φ :=
  gfp_mono pwpPre_mono (fun _ ⟨_, _, _⟩ => or_intro_l.trans fupd_intro) _

omit [BIAffine PROP] in
/-- An ordinary step into `X` or `ipwp` is in `ipwp`. -/
theorem wpPre_ipwp (hJ : Mono J) :
    wpPre S d (fun a => iprop(X a ∨ ipwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢
      ipwp S d J X E e Φ :=
  (or_intro_l.trans fupd_intro).trans (ipwp_unfold hJ).2

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `X` or `ipwp` is in `ipwp`. -/
theorem iface_ipwp (hJ : Mono J) :
    J (fun a => iprop(X a ∨ ipwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢ ipwp S d J X E e Φ :=
  (or_intro_r.trans fupd_intro).trans (ipwp_unfold hJ).2

omit [BIAffine PROP] in
/-- An ordinary step into the coinduction hypothesis `X` is in `ipwp`. -/
theorem wpPre_ipwp_coind (hJ : Mono J) : wpPre S d X (E, e, Φ) ⊢ ipwp S d J X E e Φ :=
  (wpPre_mono (fun _ => or_intro_l) _).trans (wpPre_ipwp hJ)

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in the coinduction hypothesis `X` is
in `ipwp`. -/
theorem iface_ipwp_coind (hJ : Mono J) : J X (E, e, Φ) ⊢ ipwp S d J X E e Φ :=
  (hJ (fun _ => or_intro_l) _).trans (iface_ipwp hJ)

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed by `ipwp`. -/
theorem fupd_ipwp (hJ : Mono J) : fupd S d E E (ipwp S d J X E e Φ) ⊢ ipwp S d J X E e Φ :=
  ((fupd_mono (ipwp_unfold hJ).1).trans fupd_trans).trans (ipwp_unfold hJ).2

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update satisfies `ipwp`. -/
theorem ipwp_value_fupd (hJ : Mono J) :
    fupd S d E E (Φ v) ⊢ ipwp S d J X E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans (wpPre_ipwp hJ)

omit [BIAffine PROP] in
/-- A value satisfies `ipwp` of a postcondition that holds of it. -/
theorem ipwp_value (hJ : Mono J) : Φ v ⊢ ipwp S d J X E (ofVal v : Expr) Φ :=
  fupd_intro.trans (ipwp_value_fupd hJ)

end ipwp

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
  iprop(∃ E, ⌜a.1 = NSet.union E T ∧ NSet.Disjoint E T⌝ ∗ R ∗ iwp S d J E a.2.1 a.2.2)

omit [BIAffine PROP] in
/-- The linked family at a configuration. -/
theorem linked_eq : linked S d J T R (E', e, Φ) =
    iprop(∃ E, ⌜E' = NSet.union E T ∧ NSet.Disjoint E T⌝ ∗ R ∗ iwp S d J E e Φ) :=
  rfl

omit [BIAffine PROP] in
/-- The handles and a weakest precondition with the interface at a mask `E` disjoint from `T`
are in the linked family at the mask `E ∪ T`. -/
theorem linked_intro (hE : NSet.Disjoint E T) :
    R ∗ iwp S d J E e Φ ⊢ linked S d J T R (NSet.union E T, e, Φ) := by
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
    R ∗ wpPre S d (fun a => iwp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      pwp (NSet.union S T) d (linked S d J T R) (NSet.union E T) e Φ := by
  refine Entails.trans ?_ (wpPre_pwp_coind (S := NSet.union S T) (X := linked S d J T R))
  have hforks : ∀ efs : List Expr, R ∗ ([∗list] ef ∈ efs, iwp S d J S ef forkPost) ⊢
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
theorem wp_of_iwp [Persistent R] (hJ : Mono J) (hST : NSet.Disjoint S T)
    (hlink : ∀ E e Φ, NSet.Disjoint E T →
      R ∗ J (fun a => iwp S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d (linked S d J T R) (NSet.union E T) e Φ)
    (hE : NSet.Disjoint E T) :
    R ∗ iwp S d J E e Φ ⊢ wp (NSet.union S T) d (NSet.union E T) e Φ := by
  have key : ∀ E e Φ, NSet.Disjoint E T → R ∗ iwp S d J E e Φ ⊢
      pwp (NSet.union S T) d (linked S d J T R) (NSet.union E T) e Φ := fun E e Φ hE =>
    (sep_mono_right ((iwp_unfold hJ).1.trans (fupd_lift (T := T) hST hE))).trans <|
      fupd_frame_left.trans <| (fupd_mono <| sep_or_left.1.trans <|
        or_elim (wpPre_linked hST hE) (hlink E e Φ hE)).trans fupd_pwp
  refine (linked_intro hE).trans (wp_pcoind (X := linked S d J T R) ?_)
  rintro ⟨E', e, Φ⟩
  rw [linked_eq]
  iintro ⟨%E, %hE', H⟩
  obtain ⟨rfl, hE⟩ := hE'
  iapply key E e Φ hE
  iexact H

end linking

/-! ## The coinduction hypothesis of `ipwp`: monotonicity and accumulation -/

section ipwpHyp

variable {X Y : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- `ipwp` is monotone in its coinduction hypothesis. -/
theorem ipwp_mono_hyp (hJ : Mono J) (h : ∀ a, X a ⊢ Y a) :
    ipwp S d J X E e Φ ⊢ ipwp S d J Y E e Φ :=
  gfp_mono (ipwpPre_mono hJ) (fun _ a => iwpPre_mono hJ (fun a' => or_mono (h a') .rfl) a) _

omit [BIAffine PROP] in
/-- Accumulation into the hypothesis: a family `Y` each of whose configurations satisfies `ipwp`
with the hypothesis `X` joined with `Y` satisfies `ipwp` with the hypothesis `X`. A loop inside
a proof by `ipwp` with hypothesis `X` is proved by taking its loop head as `Y`. -/
theorem ipwp_acc (hJ : Mono J)
    (h : ∀ a, Y a ⊢ ipwp S d J (fun a => iprop(X a ∨ Y a)) a.1 a.2.1 a.2.2) :
    Y (E, e, Φ) ⊢ ipwp S d J X E e Φ :=
  (h (E, e, Φ)).trans <|
    ipwp_coind hJ (Y := fun a => ipwp S d J (fun a => iprop(X a ∨ Y a)) a.1 a.2.1 a.2.2)
      fun ⟨_, _, _⟩ => (ipwp_unfold hJ).1.trans <| iwpPre_mono hJ (fun a' =>
        or_elim (or_elim or_intro_l ((h a').trans (or_intro_l.trans or_intro_r)))
          (or_intro_l.trans or_intro_r)) _

end ipwpHyp

/-! ## The interface as a base hypothesis -/

section base

variable {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- The weakest precondition with a *base hypothesis* `r`, a family at which a proof may stop:
the greatest fixed point of the step functional of `wp` with the disjunct `r`. -/
def bwp (S : NSet Nm) (d : K → PROP) (r : NSet Nm × Expr × (Val → PROP) → PROP)
    (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  gfp (iwpPre S d fun _ => r) (E, e, Φ)

omit [BIAffine PROP] in
/-- The interface as a base hypothesis: `iwp` is the greatest fixed point, in the family `W` of
the continuations of the interface operations, of the weakest precondition with the base
hypothesis `J W`. -/
theorem iwp_iff_gfp_bwp (hJ : Mono J) :
    iwp S d J E e Φ ⊣⊢ gfp (fun W a => bwp S d (J W) a.1 a.2.1 a.2.2) (E, e, Φ) := by
  have h := gfp_gfp_diag (G := fun V W => iwpPre (Expr := Expr) S d (fun _ => J W) V)
    (fun {V V' W W'} hV hW a => by
      obtain ⟨E, e, Φ⟩ := a
      exact fupd_mono (or_mono (wpPre_mono hV _) (hJ hW _))) (E, e, Φ)
  have e1 : (fun X => iwpPre (Expr := Expr) S d (fun _ => J X) X) = iwpPre S d J := by
    funext X ⟨E, e, Φ⟩; rfl
  rw [e1] at h
  exact h.symm

end base

end NoStepIndex

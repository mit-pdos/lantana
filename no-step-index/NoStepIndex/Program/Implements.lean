import NoStepIndex.Program.Link
import NoStepIndex.Program.Call

/-! # The algebra of implementations

`C.Impl S d J T R J'`: the persistent handles `R` of the invariants named in `T` implement the
calls of `C` that clients over `S` against `J` make, each at a mask that contains `T`, over
`S ∪ T` against the residual interface `J'` with the linked family as its hypothesis (the
obligation of `CallSpec.pwp_link_call`, `NoStepIndex/Program/Link.lean`).
`C.Implements S d J T₀ R₀ J'` says the same in every larger linking context. Implementations
compose: unions (`CallSpec.Implements.union`, `CallSpec.Implements.union_shared`), first-order
specifications pass through a link (`CallSpec.Implements.pass`), specifications with callbacks
pass as their shift (`CallSpec.Shift`, `CallSpec.Impl.of_shift`), the empty specification,
monotonicity and congruence (`CallSpec.Implements.empty`, `CallSpec.Implements.mono`,
`CallSpec.Implements.congr_client`), closed programs (`CallSpec.Implements.of_closed`), families
over tokens (`CallSpec.Implements.family`) and handles that are existentials or carry pure facts
(`CallSpec.Implements.exists_handle`, `CallSpec.Implements.pure_handle`).

Linking an implementation (`CallSpec.pwp_link_implements`, `_of_subset`, `_same_world`), partial
linking with a first-order residual (`CallSpec.pwp_link_residual`) or with a general residual
interface that keeps the names of the library (`Iface.KeepsNames`,
`CallSpec.pwp_link_residual_names_le`), and simultaneous linking of two implementations
(`CallSpec.pwp_link_union`, `CallSpec.pwp_link_union_iface_union`). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## Implementations -/

namespace CallSpec

/-- The handles `R` of the invariants named in `T` implement the calls of `C` made by clients
over `S` against `J`: each call at a mask `E` that contains `T` runs over `S ∪ T` at the mask
`E`, against `J'`, with the linked family as its coinduction hypothesis (the obligation of
`CallSpec.pwp_link_call`). The implementation may run client code (a callback) in tail position
or under an evaluation context of its own, with a continuation. -/
def Impl (C : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T : NSet Nm) (R : PROP) (J' : Iface PROP Nm Expr Val) :
    Prop :=
  ∀ E e Q, NSet.Subset T E →
    R ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      pwp (NSet.union S T) d J' (linked S d J T R) E e Q

/-- An implementation of the calls of `C` with its own names `T₀` and its own handles `R₀`,
usable in every larger linking context: for every set of names `T ⊇ T₀` and all persistent
handles `R` that give `R₀`. -/
def Implements (C : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T₀ : NSet Nm) (R₀ : PROP) (J' : Iface PROP Nm Expr Val) :
    Prop :=
  ∀ (T : NSet Nm) (R : PROP), Persistent R → NSet.Subset T₀ T → (R ⊢ R₀) → C.Impl S d J T R J'

variable {S : NSet Nm} {d : K → PROP} {C C₁ C₂ : CallSpec PROP Nm Expr Val}
  {J J₁ J₂ J' J'' : Iface PROP Nm Expr Val} {T T₀ T₁ T₂ : NSet Nm} {R R₀ R₁ R₂ : PROP}
  {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- The implementations of a union are the unions of implementations: the names are joined and
the handles conjoined. -/
theorem Implements.union (h₁ : C₁.Implements S d J T₁ R₁ J')
    (h₂ : C₂.Implements S d J T₂ R₂ J') :
    (C₁ ∪ C₂).Implements S d J (NSet.union T₁ T₂) iprop(R₁ ∗ R₂) J' := by
  intro T R hR hT hRR E e Q hE
  refine sep_or_left.1.trans (or_elim ?_ ?_)
  · exact h₁ T R hR (fun k hk => hT k (Or.inl hk)) (hRR.trans sep_elim_left) E e Q hE
  · exact h₂ T R hR (fun k hk => hT k (Or.inr hk)) (hRR.trans sep_elim_right) E e Q hE

omit [BIAffine PROP] in
/-- Implementations of two call specifications with the same names and the same handles are an
implementation of their union, with those names and handles. -/
theorem Implements.union_shared (h₁ : C₁.Implements S d J T₀ R₀ J')
    (h₂ : C₂.Implements S d J T₀ R₀ J') : (C₁ ∪ C₂).Implements S d J T₀ R₀ J' :=
  fun T R hR hT hRR E e Q hE => sep_or_left.1.trans
    (or_elim (h₁ T R hR hT hRR E e Q hE) (h₂ T R hR hT hRR E e Q hE))

omit [BIAffine PROP] in
/-- A first-order call specification passes through a link untouched: a call is issued again,
at the same mask, against the residual interface, which contains the interface of the
specification. -/
theorem Implements.pass [C.FirstOrder] (h : C.iface ≤ J') :
    C.Implements S d J NSet.empty iprop(emp) J' :=
  fun _ _ _ _ hR E e Q _ =>
    (sep_mono_left hR).trans <| emp_sep.1.trans <| (FirstOrder.indep _ _ E e Q).trans <|
      pwp_call_le h

omit [BIAffine PROP] in
/-- The empty call specification has every implementation. -/
theorem Implements.empty : (∅ : CallSpec PROP Nm Expr Val).Implements S d J T₀ R₀ J' :=
  fun _ _ _ _ _ _ _ _ _ => sep_false.1.trans false_elim

omit [BIAffine PROP] in
/-- Implementations are monotone: in a larger set of names, with stronger handles, against a
larger residual interface. -/
theorem Implements.mono (h : C.Implements S d J T₀ R₀ J') (hT : NSet.Subset T₀ T₁)
    (hR : R₁ ⊢ R₀) (hJ : J' ≤ J'') : C.Implements S d J T₁ R₁ J'' :=
  fun T R hp hT' hR' E e Q hE =>
    (h T R hp (hT.trans hT') (hR'.trans hR) E e Q hE).trans (gwp_mono_iface hJ)

omit [BIAffine PROP] in
/-- An implementation depends on the client interface only up to equivalence. -/
theorem Implements.congr_client (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₁)
    (h : C.Implements S d J₁ T₀ R₀ J') : C.Implements S d J₂ T₀ R₀ J' :=
  fun T R hp hT hR E e Q hE =>
    (sep_mono_right (C.mono (fun _ => gwp_mono_iface h₂) E e Q)).trans <|
      (h T R hp hT hR E e Q hE).trans (pwp_mono_hyp fun _ => linked_mono_iface h₁)

/-- An implementation by closed programs: if every call of `C` at a mask `E` that contains the
names `T₀`, with the handles `R₀`, is a closed weakest precondition over `S ∪ T₀` at the mask `E`
(against the empty interface, at the empty hypothesis), then `R₀` implements `C` with the names
`T₀`, against every residual interface. The closed weakest preconditions move to every larger
linking context by `pwp_weaken`; such an implementation continues into no callback. -/
theorem Implements.of_closed
    (h : ∀ E e Q, NSet.Subset T₀ E →
      R₀ ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T₀) d ∅ ⊥ E e Q) :
    C.Implements S d J T₀ R₀ J' :=
  fun _ _ _ hT hR E e Q hE =>
    (sep_mono_left hR).trans <| (h E e Q (hT.trans hE)).trans <|
      pwp_weaken (.of_subset fun k hk => Or.imp id (hT k) hk) (Iface.empty_le J')
        (NSet.Subset.refl E)

/-- **The implementation of a family.** Per-instance implementations, with the names `T₀` and
the persistent handles `Rh h`, implement the family over the tokens `tok` with the names `T₀`
and the handles `R₀`, if the handles `R₀` and the token of an instance give that instance's
handle (`hlook`), under a masked update over the linked domain `S ∪ T` at the mask `E` of the
call, for all names `T ⊇ T₀` and masks `E ⊇ T`. The intended `R₀` is an invariant named in `T₀`
that holds the handles of all registered instances; the lookup opens it, copies the persistent
handle out and closes it. A call of the instance `h` looks the handle up and runs the
implementation of `h` with the handles `R ∗ Rh h`; its continuations, in the linked family of
those handles, are in the linked family of `R` (`linked_mono_handle`). Instances with names of
their own are first given common names `T₀` that contain them all (`Implements.mono`). -/
theorem Implements.family {H : Type _} {tok : H → PROP} {C : H → CallSpec PROP Nm Expr Val}
    {Rh : H → PROP} [∀ h, Persistent (Rh h)]
    (himpl : ∀ h, (C h).Implements S d J T₀ (Rh h) J')
    (hlook : ∀ h T E, NSet.Subset T₀ T → NSet.Subset T E →
      R₀ ∗ tok h ⊢ fupd (NSet.union S T) d E E (Rh h)) :
    (CallSpec.family tok C).Implements S d J T₀ R₀ J' := by
  intro T R hR hT hRR E e Q hE
  haveI := hR
  rw [family_spec]
  iintro ⟨#HR, %h, Htok, H⟩
  ihave HR₀ := hRR $$ HR
  ihave Hlook := hlook h T E hT hE $$ [HR₀ Htok]
  · isplitl [HR₀]
    · iexact HR₀
    · iexact Htok
  iapply fupd_gwp
  imod Hlook with #HRh
  imodintro
  iapply pwp_mono_hyp fun _ => linked_mono_handle (R := iprop(R ∗ Rh h)) (R' := R) sep_elim_left
  iapply himpl h T iprop(R ∗ Rh h) inferInstance hT sep_elim_right E e Q hE
  isplitl []
  · isplitl []
    · iexact HR
    · iexact HRh
  · iexact H

/-- A handle that is an existential over persistent handles implements what each of them
implements: the witness is taken from the handle of the linking context, and the implementation
runs with that handle added (`linked_mono_handle`). -/
theorem Implements.exists_handle {A : Type _} {Rh : A → PROP} [∀ a, Persistent (Rh a)]
    (h : ∀ a, C.Implements S d J T₀ (Rh a) J') :
    C.Implements S d J T₀ iprop(∃ a, Rh a) J' := by
  intro T R hR hT hRR E e Q hE
  iintro ⟨#HR, H⟩
  ihave ⟨%a, #Ha⟩ := hRR $$ HR
  iapply pwp_mono_hyp fun _ => linked_mono_handle (R := iprop(R ∗ Rh a)) (R' := R) sep_elim_left
  iapply h a T _ inferInstance hT sep_elim_right E e Q hE
  isplitl []
  · isplitl []
    · iexact HR
    · iexact Ha
  · iexact H

/-- A handle that carries a pure fact implements what the rest of it implements under that
fact. -/
theorem Implements.pure_handle {φ : Prop} (h : φ → C.Implements S d J T₀ R₀ J') :
    C.Implements S d J T₀ iprop(⌜φ⌝ ∗ R₀) J' := by
  intro T R hR hT hRR E e Q hE
  iintro ⟨#HR, H⟩
  ihave ⟨%hφ, -⟩ := hRR $$ HR
  iapply h hφ T R hR hT (hRR.trans sep_elim_right) E e Q hE
  isplitl []
  · iexact HR
  · iexact H

/-- Linking an implementation: a weakest precondition against the interface of `C` over `S`,
with the persistent handles `R` of the invariants named in `T`, at any mask `E`, is one against
the composable residual interface `J'` over `S ∪ T` at the mask `E ∪ T`, if `R` implements `C`.
No condition relates `S`, `E` and `T`. -/
theorem pwp_link_implements [J'.Composable] [Persistent R]
    (h : C.Implements S d C.iface T R J') :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  pwp_link_call_mask_union (h T R inferInstance (NSet.Subset.refl T) .rfl)

/-- `pwp_link_implements` at a mask `E` that contains `T`: the result is at the mask `E`. -/
theorem pwp_link_implements_of_subset [J'.Composable] [Persistent R]
    (h : C.Implements S d C.iface T R J') (hE : NSet.Subset T E) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ :=
  pwp_link_call (h T R inferInstance (NSet.Subset.refl T) .rfl) hE

/-- Partial linking: a weakest precondition against the interface of `C₁ ∪ C₂`, where `R`
implements `C₁` and the first-order `C₂` is contained in the residual interface `J'`, is one
against `J'`. The calls of `C₂` pass through the link. -/
theorem pwp_link_residual [J'.Composable] [Persistent R] [C₂.FirstOrder]
    (h₁ : C₁.Implements S d (C₁ ∪ C₂).iface T R J') (h₂ : C₂.iface ≤ J') :
    R ∗ pwp S d (C₁ ∪ C₂).iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  pwp_link_implements ((h₁.union (Implements.pass h₂)).mono
    (fun _ hk => hk.elim id False.elim) sep_emp.2 (Iface.le_refl J'))

/-- Simultaneous linking: a weakest precondition against the interface of `C₁ ∪ C₂`, where
`R₁` implements `C₁` and `R₂` implements `C₂`, both for clients against `C₁ ∪ C₂` (so a callback
may call both), is one against the residual interface `J'` over `S ∪ (T₁ ∪ T₂)`. -/
theorem pwp_link_union [J'.Composable] [Persistent R₁] [Persistent R₂]
    (h₁ : C₁.Implements S d (C₁ ∪ C₂).iface T₁ R₁ J')
    (h₂ : C₂.Implements S d (C₁ ∪ C₂).iface T₂ R₂ J') :
    iprop(R₁ ∗ R₂) ∗ pwp S d (C₁ ∪ C₂).iface ⊥ E e Φ ⊢
      pwp (NSet.union S (NSet.union T₁ T₂)) d J' ⊥ (NSet.union E (NSet.union T₁ T₂)) e Φ :=
  pwp_link_implements (h₁.union h₂)

/-- `pwp_link_union` for a client interface written as the union of the two interfaces. -/
theorem pwp_link_union_iface_union [J'.Composable] [Persistent R₁] [Persistent R₂]
    (h₁ : C₁.Implements S d (C₁.iface ∪ C₂.iface) T₁ R₁ J')
    (h₂ : C₂.Implements S d (C₁.iface ∪ C₂.iface) T₂ R₂ J') :
    iprop(R₁ ∗ R₂) ∗ pwp S d (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢
      pwp (NSet.union S (NSet.union T₁ T₂)) d J' ⊥ (NSet.union E (NSet.union T₁ T₂)) e Φ :=
  (sep_mono_right gwp_iface_union.2).trans <| pwp_link_union
    (h₁.congr_client union_iface_le iface_union_le)
    (h₂.congr_client union_iface_le iface_union_le)

/-! ### Shifted call specifications -/

omit [BIAffine PROP] in
/-- The implementation of a union in one linking context is the union of the implementations. -/
theorem Impl.union (h₁ : C₁.Impl S d J T R J') (h₂ : C₂.Impl S d J T R J') :
    (C₁ ∪ C₂).Impl S d J T R J' :=
  fun E e Q hE => sep_or_left.1.trans (or_elim (h₁ E e Q hE) (h₂ E e Q hE))

omit [BIAffine PROP] in
/-- An implementation in one linking context depends on the client interface only up to
equivalence. -/
theorem Impl.congr_client (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₁) (h : C.Impl S d J₁ T R J') :
    C.Impl S d J₂ T R J' :=
  fun E e Q hE =>
    (sep_mono_right (C.mono (fun _ => gwp_mono_iface h₂) E e Q)).trans <|
      (h E e Q hE).trans (pwp_mono_hyp fun _ => linked_mono_iface h₁)

/-- The calls of `C` by clients over `S` against `J` are calls of `C'` in the world linked with
the names `T` and the handles `R`: a call at a mask `E` that contains `T` is one of `C'` at the
same mask, with its callbacks moved to the linked family or to weakest preconditions against the
residual interface `J'` with that family as their hypothesis. A specification with callbacks
passes through a link as its shift (`Impl.of_shift`). No library or example of the development
links through a shift; the check below (a specification with a callback, `handOver`) is what
tests it. -/
def Shift (C C' : CallSpec PROP Nm Expr Val) (S : NSet Nm) (d : K → PROP)
    (J : Iface PROP Nm Expr Val) (T : NSet Nm) (R : PROP) (J' : Iface PROP Nm Expr Val) : Prop :=
  ∀ E e Q, NSet.Subset T E →
    R ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      C'.spec (fun a => iprop(linked S d J T R a ∨
        pwp (NSet.union S T) d J' (linked S d J T R) a.1 a.2.1 a.2.2)) E e Q

variable {C' C₁' C₂' : CallSpec PROP Nm Expr Val}

omit [BIAffine PROP] in
/-- A shifted call specification is implemented by issuing its calls again: if the calls of `C`
shift to calls of `C'` and the residual interface contains the interface of `C'`, then `R`
implements `C`. -/
theorem Impl.of_shift (hs : C.Shift C' S d J T R J') (h : C'.iface ≤ J') :
    C.Impl S d J T R J' :=
  fun E e Q hE => (hs E e Q hE).trans (pwp_call_le h)

/-- A first-order call specification shifts to itself: its calls take no callback. -/
theorem Shift.of_firstOrder [C.FirstOrder] : C.Shift C S d J T R J' :=
  fun E e Q _ => sep_elim_right.trans (FirstOrder.indep _ _ E e Q)

omit [BIAffine PROP] in
/-- The shifts of two call specifications give a shift of their union. -/
theorem Shift.union (h₁ : C₁.Shift C₁' S d J T R J') (h₂ : C₂.Shift C₂' S d J T R J') :
    (C₁ ∪ C₂).Shift (C₁' ∪ C₂') S d J T R J' :=
  fun E e Q hE => sep_or_left.1.trans (or_mono (h₁ E e Q hE) (h₂ E e Q hE))

omit [BIAffine PROP] in
/-- The shifts of the instances of a family give a shift of the family, over the same tokens:
the token of the instance called passes through. -/
theorem Shift.family {H : Type _} {tok : H → PROP} {C C' : H → CallSpec PROP Nm Expr Val}
    (hs : ∀ h, (C h).Shift (C' h) S d J T R J') :
    (CallSpec.family tok C).Shift (CallSpec.family tok C') S d J T R J' :=
  fun E e Q hE => sep_exists_left.1.trans <| exists_mono fun h =>
    sep_left_comm.1.trans (sep_mono_right (hs h E e Q hE))

omit [BIAffine PROP] in
/-- A shift depends on the client interface only up to equivalence. -/
theorem Shift.congr_client (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ J₁) (h : C.Shift C' S d J₁ T R J') :
    C.Shift C' S d J₂ T R J' :=
  fun E e Q hE =>
    (sep_mono_right (C.mono (fun _ => gwp_mono_iface h₂) E e Q)).trans <|
      (h E e Q hE).trans (C'.mono (fun _ => or_mono (linked_mono_iface h₁)
        (pwp_mono_hyp fun _ => linked_mono_iface h₁)) _ _ _)

/-- A call specification with one callback at a fixed mask, for the check that `Shift` holds of
a specification with a callback: the call `c` hands over the callback `f`, a weakest
precondition at the mask `M` with the postcondition `True`, and returns `v`. -/
private def handOver (c : Expr) (hc : toVal c = none) (M : NSet Nm) (f : Expr) (v : Val) :
    CallSpec PROP Nm Expr Val where
  spec W _ e Q := iprop(⌜e = c⌝ ∗ W (M, f, fun _ => iprop(True)) ∗ Q v)
  mono _ _ h _ _ _ := sep_mono_right (sep_mono_left (h _))
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, HW, HQ⟩, H⟩
    isplitr
    · ipureintro; exact he
    isplitl [HW]
    · iexact HW
    · iapply H
      iexact HQ
  not_value _ _ _ _ := by
    iintro ⟨%he, -⟩
    ipureintro
    exact he ▸ hc
  mask_mono _ _ _ _ _ _ := .rfl

/-- A specification with a callback at the mask `M` shifts, for every client interface and any
names `T`, to the specification with the callback at the mask `M ∪ T`: the callback is
raised to that mask (`gwp_mask_mono`), and with the handles it makes up the linked family there.
So the handles implement it against the interface of the shifted specification. -/
example {c : Expr} (hc : toVal c = none) {M : NSet Nm} {f : Expr} {v : Val} :
    (handOver c hc M f v).Shift (handOver c hc (NSet.union M T) f v) S d J T R J' ∧
      (handOver c hc M f v).Impl S d J T R (handOver c hc (NSet.union M T) f v).iface := by
  have hs : ∀ J', (handOver c hc M f v).Shift (handOver c hc (NSet.union M T) f v)
      S d J T R J' := by
    intro J' E e Q _
    dsimp only [handOver]
    iintro ⟨HR, %he, H, HQ⟩
    isplitr
    · ipureintro; exact he
    isplitl [HR H]
    · ileft
      iapply linked_intro (NSet.subset_union_right M T)
      isplitl [HR]
      · iexact HR
      · iapply gwp_mask_mono (NSet.subset_union_left M T)
        iexact H
    · iexact HQ
  exact ⟨hs J', Impl.of_shift (hs _) (Iface.le_refl _)⟩

/-- Linking in the same world: when the names `T` of the library are already in the client's
domain `S`, the linked program is over `S` itself (`S ∪ T = S`), at the client's mask, if that
mask contains `T`. -/
theorem pwp_link_implements_same_world [J'.Composable] [Persistent R]
    (h : C.Implements S d C.iface T R J') (hTS : NSet.Subset T S) (hE : NSet.Subset T E) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp S d J' ⊥ E e Φ := by
  have hS : NSet.union S T = S := NSet.ext fun k => ⟨fun hk => hk.elim id (hTS k), Or.inl⟩
  exact (pwp_link_implements_of_subset h hE).trans (by rw [hS])

/-! ### Families without ghost state

Two checks that `Implements.family` is usable, with tokens and lookups that need no ghost
state. -/

/-- A family over `Unit` with the trivial token implements what its one instance implements, with
persistent handles: the lookup returns the handles themselves. -/
example [Persistent R₀] (h : C.Implements S d J T₀ R₀ J') :
    (family (fun _ : Unit => iprop(True)) fun _ => C).Implements S d J T₀ R₀ J' :=
  Implements.family (Rh := fun _ => R₀) (fun _ => h) fun _ _ _ _ _ =>
    sep_elim_left.trans fupd_intro

/-- A family whose handles are all given at once, as the conjunction `∀ h, Rh h` of persistent
handles, for any tokens: the lookup projects the handle of the instance out of the
conjunction. -/
example {H : Type _} {tok : H → PROP} {C : H → CallSpec PROP Nm Expr Val} {Rh : H → PROP}
    [∀ h, Persistent (Rh h)] (himpl : ∀ h, (C h).Implements S d J T₀ (Rh h) J') :
    (family tok C).Implements S d J T₀ iprop(∀ h, Rh h) J' :=
  Implements.family himpl fun h _ _ _ _ => sep_elim_left.trans ((forall_elim h).trans fupd_intro)

end CallSpec

/-! ## Residual interfaces that keep the names of a library

`CallSpec.pwp_link_residual` leaves a *first-order call specification* in the residual
interface. A general residual interface `J` (one with callbacks, or one that is not a call
specification) passes through the link of a library with the names `T` when its operations at a
mask that contains `T` continue only at masks that contain `T` (`Iface.KeepsNames J T`): the
continuations, with the handles, are then in the linked family (`linked_intro`), and the
operation is issued again against `J`, or against any composable interface that contains `J`
(`CallSpec.pwp_link_residual_names_le`, which also needs `J` to frame the persistent handles into
its continuations; `CallSpec.pwp_link_residual_names` with `J` itself). The empty interface, unions, the
interfaces of first-order call specifications and families keep every set of names
(`Iface.keepsNames_empty`, `Iface.keepsNames_union`, `CallSpec.keepsNames_iface`,
`Iface.keepsNames_family`); the interface of a call specification keeps `T` when its callbacks at
a mask that contains `T` are at masks that contain `T` (`CallSpec.keepsNames_iface_of`). An
interface that hands a callback over at a mask without `T` does not: the callback could call the
library where its invariants cannot be opened. -/

section keepsNames

/-- The operations of `J` at a mask that contains the names `T` continue only at masks that
contain `T`. -/
class Iface.KeepsNames (J : Iface PROP Nm Expr Val) (T : NSet Nm) : Prop where
  /-- The continuations of an operation at a mask that contains `T` are at masks that contain
  `T`. -/
  keeps : ∀ (W : NSet Nm × Expr × (Val → PROP) → PROP) E e Φ, NSet.Subset T E →
    J W (E, e, Φ) ⊢ J (fun a => iprop(⌜NSet.Subset T a.1⌝ ∗ W a)) (E, e, Φ)

variable {T : NSet Nm}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty interface keeps every set of names: it has no operation. -/
instance Iface.keepsNames_empty : (∅ : Iface PROP Nm Expr Val).KeepsNames T :=
  ⟨fun _ _ _ _ _ => .rfl⟩

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The union of two interfaces that keep the names `T` keeps them. -/
instance Iface.keepsNames_union {J₁ J₂ : Iface PROP Nm Expr Val} [h₁ : J₁.KeepsNames T]
    [h₂ : J₂.KeepsNames T] : (J₁ ∪ J₂).KeepsNames T :=
  ⟨fun W E e Φ hE => or_mono (h₁.keeps W E e Φ hE) (h₂.keeps W E e Φ hE)⟩

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification keeps the names `T` when the callbacks of every call at
a mask that contains `T` are at masks that contain `T`: the continuation of the caller is at the
mask of the call. -/
theorem CallSpec.keepsNames_iface_of {C : CallSpec PROP Nm Expr Val}
    (h : ∀ W E e Q, NSet.Subset T E →
      C.spec W E e Q ⊢ C.spec (fun a => iprop(⌜NSet.Subset T a.1⌝ ∗ W a)) E e Q) :
    C.iface.KeepsNames T :=
  ⟨fun W E e Φ hE => by
    rw [CallSpec.iface_eq, CallSpec.iface_eq]
    refine exists_mono fun ctx => exists_mono fun e' => sep_mono_right ?_
    refine (h W E e' _ hE).trans (C.mono_post fun v => ?_)
    exact (sep_emp.2.trans (sep_mono_right (pure_intro hE))).trans sep_comm.1⟩

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a first-order call specification keeps every set of names: its only
continuation is the caller's, at the mask of the call. -/
instance CallSpec.keepsNames_iface {C : CallSpec PROP Nm Expr Val} [hC : C.FirstOrder] :
    C.iface.KeepsNames T :=
  CallSpec.keepsNames_iface_of fun W _ _ _ _ => hC.indep W _ _ _ _

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A family of interfaces that keep the names `T` keeps them. -/
instance Iface.keepsNames_family {H : Type _} {tok : H → PROP} {J : H → Iface PROP Nm Expr Val}
    [hJ : ∀ h, (J h).KeepsNames T] : (Iface.family tok J).KeepsNames T :=
  ⟨fun W E e Φ hE => exists_mono fun h => sep_mono_right ((hJ h).keeps W E e Φ hE)⟩

variable {S : NSet Nm} {d : K → PROP} {C : CallSpec PROP Nm Expr Val} {J : Iface PROP Nm Expr Val}
  {R : PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- **Partial linking with a general residual interface.** A weakest precondition against the
interface of `C` joined with an interface `J`, where `R` implements `C` for clients against that
union with the names `T`, and `J` is monotone in the mask, frames persistent propositions and
keeps the names `T`, is one against every composable interface `J'` that contains `J`, over
`S ∪ T`, at a mask that contains `T`. A call of `C` is implemented (`CallSpec.iface_pwp_linked`,
as in `CallSpec.pwp_link_call`); an operation of `J` is issued again, as one of `J'`, with its
continuations in the linked family. `CallSpec.pwp_link_residual` is the case of a first-order
call specification, with no condition on framing. -/
theorem CallSpec.pwp_link_residual_names_le {J' : Iface PROP Nm Expr Val} [J.MaskMono]
    [J.PersFrame] [J.KeepsNames T] [J'.Composable] [Persistent R] (hJ : J ≤ J')
    (h : C.Impl S d (C.iface ∪ J) T R J') (hE : NSet.Subset T E) :
    R ∗ pwp S d (C.iface ∪ J) ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  refine pwp_link (fun E e Φ hE => ?_) hE
  rw [Iface.union_apply]
  refine sep_or_left.1.trans (or_elim (CallSpec.iface_pwp_linked h hE) ?_)
  refine (sep_mono_right (Iface.KeepsNames.keeps _ E e Φ hE)).trans <|
    (Iface.PersFrame.pers_frame R _ _).trans <|
      (J.mono (fun a => ?_) _).trans <| (hJ _ _).trans iface_pwp_coind
  iintro ⟨#HR, %hT, Hwp⟩
  iapply linked_intro hT
  isplitl []
  · iexact HR
  · iexact Hwp

/-- `CallSpec.pwp_link_residual_names_le` with the residual interface `J` itself, which is then
asked to be composable. -/
theorem CallSpec.pwp_link_residual_names [J.Composable] [J.PersFrame] [J.KeepsNames T]
    [Persistent R] (h : C.Impl S d (C.iface ∪ J) T R J) (hE : NSet.Subset T E) :
    R ∗ pwp S d (C.iface ∪ J) ⊥ E e Φ ⊢ pwp (NSet.union S T) d J ⊥ E e Φ :=
  CallSpec.pwp_link_residual_names_le (Iface.le_refl J) h hE

end keepsNames

end NoStepIndex

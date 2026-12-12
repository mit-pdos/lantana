module

public import NoStepIndex.ProgramLogic.Judgment.World
public import NoStepIndex.ProgramLogic.Judgment.CallSpec

/-! # Linking

Linking is simulation (`pwp_bot_sim`, `NoStepIndex/ProgramLogic/Judgment/World.lean`) from the client's
weakest precondition at the empty hypotheses: the client's steps move to the larger domain
`S ∪ T` at the same mask, the threads it forks move to the mask `S ∪ T`, and its operations are
the obligations of the implementation, which may use the persistent handles `R` of the
invariants named in `T`.

* `pwp_link_frame`: against any interface, every operation at every mask at which it is offered
  is implemented with the client's weakest precondition and the handles as the hypothesis.
* `pwp_link`: against an interface that is monotone in the mask, at a mask that contains `T`,
  every operation at a mask that contains `T` is implemented with the *linked family*
  (`linked S d J T R`: client code with the handles, at a mask that contains `T`) as the
  hypothesis; after a step the implementation continues as client code in tail position
  (`linked_intro`) or under an evaluation context of its own (`linked_intro_ctx`). A client at
  any mask `E` is linked at `E ∪ T` (`pwp_link_mask_union`).
* For a call specification the obligation is the usual one, without evaluation contexts
  (`CallSpec.iface_pwp_linked`, `CallSpec.pwp_link_call`, `CallSpec.pwp_link_call_mask_union`),
  against a composable residual interface.

The algebra of implementations stated over these is in `NoStepIndex/ProgramLogic/Judgment/Implements.lean`.
-/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

/-! ## Linking

Linking is simulation from the client's weakest precondition at the empty hypotheses
(`pwp_bot_sim`): a map `ρ` from the client's families to the linked program's, a left adjoint that
commutes with the closures, carries the client's judgment into the linked program's if one step
of the client, under `ρ`, is a weakest precondition of the linked program whose guarded hypothesis
contains the image of the client's judgment. A step of the program is one over `S ∪ T`, with the
handles framed into the reduct and the forked threads (which go from the mask `S` to the mask
`S ∪ T`); an operation of the client's interface is the obligation of the implementation. No
compatibility of the client's closure with its step is needed, so no law of the client's
interface is needed for that.

* `pwp_link_frame`, along the map `R ∗ ·`: against **any** client interface `J`, if every
  operation of `J`, at every mask at which `J` offers it, is implemented over `S ∪ T` at that
  mask, with the client's judgment with the handles as the guarded hypothesis. An interface
  whose operations need the names of the library in the mask says so in its operations.
* `pwp_link`, along the map `linkMap T R` (the handles, at the masks that contain `T`, closed
  upward in the mask), whose image of the client's judgment is the *linked family* `linked`
  (`linkMap_pwp`): client code against `J` over `S` with the handles `R`, at a mask that contains
  `T`. The obligation is asked only at the masks that contain `T`, so the client's interface must
  be monotone in the mask (`Iface.MaskMono`): an operation used at a smaller mask is implemented
  at the mask of the target. Without it the statement is false: against the interface with the
  one operation `J W (E, e, Φ) := ⌜E = ∅⌝` the obligation is empty for nonempty `T`, while the
  client's judgment holds of every expression at every mask (the operation at the mask `∅`, then
  the growth of the mask). `pwp_link_mask_union` is its form for a client at any mask.

A proof of an operation of `J` by the implementation (`hlink` of `pwp_link`) is a weakest
precondition over `S ∪ T` whose guarded hypothesis is the linked family: after its first step it
may return to client code in tail position (`linked_intro`, with `gwp_base`), or run client code
under an evaluation context of its own with a continuation (`linked_intro_ctx`, by the bind
closure), and that continuation may run client code again in the same way. Nothing else is needed
of the family: bind, weakening and masked updates are closures of the judgment, so `linked` is a
plain family, not a fixed point. A step of the client with the handles is a step over `S ∪ T` into
`linked`, at the same mask (`wpPre_linked`).

`CallSpec.pwp_link_call` is the form of `pwp_link` for a call specification, with one obligation
per call and no evaluation context of the client (the context is put back by
`gwp_bind_guarded`, for a composable residual interface). -/

section linking

variable {J' : Iface PROP Nm Expr Val} {T : NSet Nm} {R : PROP} {E : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP}

/-- The linked family, the guarded hypothesis of linking (`pwp_link`): client code against `J`
over `S` with the handles `R`, at a mask that contains `T`. -/
def linked (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val) (T : NSet Nm)
    (R : PROP) : NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(⌜NSet.Subset T a.1⌝ ∗ R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2)

omit [BIAffine PROP] in
/-- The linked family at a configuration. -/
theorem linked_eq :
    linked S d J T R (E, e, Φ) = iprop(⌜NSet.Subset T E⌝ ∗ R ∗ pwp S d J ⊥ E e Φ) :=
  rfl

omit [BIAffine PROP] in
/-- The handles and client code against `J` over `S`, at a mask `E` that contains `T`, are in the
linked family at the mask `E`. -/
theorem linked_intro (hE : NSet.Subset T E) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ linked S d J T R (E, e, Φ) := by
  rw [linked_eq]
  iintro ⟨HR, Hwp⟩
  isplitr
  · ipureintro; exact hE
  isplitl [HR]
  · iexact HR
  · iexact Hwp

omit [BIAffine PROP] in
/-- Running client code under an evaluation context of the implementation: the handles, the
weakest precondition of the client code `e₀` against `J` over `S` at a mask `E` that contains
`T`, and a continuation of the implementation for the values it returns give the
implementation at `ctx e₀`, with the linked family usable at once. -/
theorem linked_intro_ctx (ctx : Expr → Expr) [Context ctx] (hE : NSet.Subset T E)
    {e₀ : Expr} :
    R ∗ pwp S d J ⊥ E e₀ Ψ ∗
      (∀ v, Ψ v -∗ gwp (NSet.union S T) d J' (linked S d J T R) (linked S d J T R) E
        (ctx (ofVal v)) Φ) ⊢
      gwp (NSet.union S T) d J' (linked S d J T R) (linked S d J T R) E (ctx e₀) Φ := by
  iintro ⟨HR, Hwp, HK⟩
  iapply gwp_bind_wand ctx (Ψ := Ψ)
  isplitl [HR Hwp]
  · iapply gwp_base
    iapply linked_intro hE
    isplitl [HR]
    · iexact HR
    · iexact Hwp
  · iexact HK

omit [BIAffine PROP] in
/-- The linked family is monotone in the client interface. -/
theorem linked_mono_iface {J₂ : Iface PROP Nm Expr Val} (h : J ≤ J₂)
    {a : NSet Nm × Expr × (Val → PROP)} :
    linked S d J T R a ⊢ linked S d J₂ T R a :=
  sep_mono_right (sep_mono_right (gwp_mono_iface h))

omit [BIAffine PROP] in
/-- The linked family is monotone in the handles. -/
theorem linked_mono_handle {R' : PROP} (h : R ⊢ R') {a : NSet Nm × Expr × (Val → PROP)} :
    linked S d J T R a ⊢ linked S d J T R' a :=
  sep_mono_right (sep_mono_left h)

/-- The step case of linking: a step of the program over `S` into weakest preconditions against
`J` at the empty hypothesis, with the handles, is a weakest precondition over `S ∪ T`, against
any interface, with the linked family as its guarded hypothesis, at the same mask `E`, which
contains `T`. The reduct and every forked thread receive the handles; forked threads go from
the mask `S` to the mask `S ∪ T` (`gwp_mask_mono`). -/
theorem wpPre_linked [Persistent R] {r : NSet Nm × Expr × (Val → PROP) → PROP}
    (hE : NSet.Subset T E) :
    R ∗ wpPre S d (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      gwp (NSet.union S T) d J' r (linked S d J T R) E e Φ :=
  wpPre_sep_persistent.trans <| (wpPre_mono_world
    (fun _ _ _ => fupd_mono_domain (NSet.subset_union_left S T)) (NSet.Subset.refl E)
    (fun _ _ => (linked_intro hE).trans gwp_base)
    (fun _ _ => ((sep_mono_right (gwp_mask_mono (NSet.subset_union_left S T))).trans
      (linked_intro (NSet.subset_union_right S T))).trans gwp_base)).trans wpPre_gwp

/-- **Linking against any interface.** A weakest precondition against any interface `J` over
`S`, with persistent handles `R`, is a weakest precondition against any residual interface `J'`
over `S ∪ T` at the same mask, provided every operation of `J`, at every mask at which `J` offers
it, is implemented over `S ∪ T` at that mask by a weakest precondition against `J'` whose guarded
hypothesis is the client's weakest precondition with the handles (`hlink`). No law of `J` is
needed and no condition relates `S`, `T` and the mask. (`pwp_bot_sim` along the frame `R ∗ ·`: a
step of the client is a step over `S ∪ T`, its forked threads go from the mask `S` to the mask
`S ∪ T`; an operation is `hlink`.) An interface whose operations need the names `T` in the mask
says so in its operations; `pwp_link` is the form in which the obligation is asked only at the
masks that contain `T`. -/
theorem pwp_link_frame [Persistent R]
    (hlink : ∀ E e Φ, R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      pwp (NSet.union S T) d J' (fun a => iprop(R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2)) E e Φ) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  have hST : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁ E₂ P :=
    fun _ _ _ => fupd_mono_domain (NSet.subset_union_left S T)
  refine Lattice.pi_le_iff_entails.1 (pwp_bot_sim (ρ := fun x a => iprop(R ∗ x a))
    (ρ' := fun y a => iprop(R -∗ y a)) (F₂ := wpStep (NSet.union S T) d J')
    (clo₂ := wpClo (NSet.union S T) d) (r₂ := ⊥) (g₂ := ⊥) wpStep_monotone wpClo_monotone
    frame_galois (fun x => Lattice.pi_le_iff_entails.2 fun a =>
      (wpClo_sep_persistent a).trans (wpClo_mono_world hST a))
    fun g' _ hl => ?_) (E, e, Φ)
  have hl' : ∀ a, iprop(R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2) ⊢ g' a := Lattice.pi_le_iff_entails.1 hl
  refine Lattice.pi_le_iff_entails.2 fun ⟨E', e', Φ'⟩ => ?_
  change iprop(R ∗ wpStep S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E', e', Φ')) ⊢
    gwp (NSet.union S T) d J' ⊥ g' E' e' Φ'
  iintro ⟨#HR, H⟩
  icases wpStep_elim $$ H with H
  imod hST _ _ _ $$ H with H
  icases H with (H | H)
  · iapply wpPre_gwp
    iapply wpPre_mono_world hST (NSet.Subset.refl E')
      (W := fun a => iprop(R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2))
      (W' := fun a => gwp (NSet.union S T) d J' g' g' a.1 a.2.1 a.2.2)
      (fun _ _ => (hl' _).trans gwp_base)
      (fun _ _ => (hl' _).trans (gwp_base.trans (gwp_mask_mono (NSet.subset_union_left S T))))
    iapply wpPre_sep_persistent
    isplitl []
    · iexact HR
    · iexact H
  · iapply gwp_hyp_mono (fun _ => .rfl) hl'
    iapply hlink
    isplitl []
    · iexact HR
    · iexact H

/-- The linking map: a family `x` of the client with the handles `R`, at the masks that contain
`T`, closed upward in the mask. `pwp_link` is simulation along it; its image of the client's
weakest precondition is the linked family (`linkMap_pwp`). -/
def linkMap (T : NSet Nm) (R : PROP) (x : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(⌜NSet.Subset T a.1⌝ ∗ R ∗ ∃ E', ⌜NSet.Subset E' a.1⌝ ∗ x (E', a.2.1, a.2.2))

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A configuration of `x` with the handles is in the linking map at every larger mask that
contains `T`. -/
theorem linkMap_intro {x : NSet Nm × Expr × (Val → PROP) → PROP} {E₁ : NSet Nm}
    (hT : NSet.Subset T E) (hE : NSet.Subset E₁ E) :
    R ∗ x (E₁, e, Φ) ⊢ linkMap T R x (E, e, Φ) := by
  dsimp only [linkMap]
  iintro ⟨HR, Hx⟩
  isplitr
  · ipureintro; exact hT
  isplitl [HR]
  · iexact HR
  iexists E₁
  isplitr
  · ipureintro; exact hE
  · iexact Hx

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The linking map is a left adjoint. -/
theorem linkMap_galois (x y : NSet Nm × Expr × (Val → PROP) → PROP) :
    linkMap T R x ≤ y ↔ x ≤ fun a => iprop(∀ E, ⌜NSet.Subset a.1 E⌝ -∗ ⌜NSet.Subset T E⌝ -∗
      R -∗ y (E, a.2.1, a.2.2)) := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  constructor
  · rintro h ⟨E₁, e₁, Φ₁⟩
    iintro Hx %E₂ %hE %hT HR
    iapply h (E₂, e₁, Φ₁)
    iapply linkMap_intro hT hE
    isplitl [HR]
    · iexact HR
    · iexact Hx
  · rintro h ⟨E₂, e₂, Φ₂⟩
    dsimp only [linkMap]
    iintro ⟨%hT, HR, %E₁, %hE, Hx⟩
    iapply (h (E₁, e₂, Φ₂)) $$ Hx %E₂ %hE %hT HR

omit [ProgramG PROP State Val] in
/-- The linking map carries the closure over `S` into the closure over `S ∪ T`: it is closed
upward in the mask, so bind and the masked update move to the larger mask, and the smaller mask
of a weakening is absorbed by the map. -/
theorem linkMap_wpClo [Persistent R] (x : NSet Nm × Expr × (Val → PROP) → PROP)
    (a : NSet Nm × Expr × (Val → PROP)) :
    linkMap T R (wpClo S d x) a ⊢ wpClo (NSet.union S T) d (linkMap T R x) a := by
  obtain ⟨E, e, Φ⟩ := a
  have hST : ∀ {E₁ E₂ : NSet Nm} {P : PROP}, fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁ E₂ P :=
    fupd_mono_domain (NSet.subset_union_left S T)
  change iprop(⌜NSet.Subset T E⌝ ∗ R ∗ ∃ E₁, ⌜NSet.Subset E₁ E⌝ ∗
      (bindClo x (E₁, e, Φ) ∨ weakenClo S d x (E₁, e, Φ) ∨ fupdClo S d x (E₁, e, Φ))) ⊢
    iprop(bindClo (linkMap T R x) (E, e, Φ) ∨
      weakenClo (NSet.union S T) d (linkMap T R x) (E, e, Φ) ∨
      fupdClo (NSet.union S T) d (linkMap T R x) (E, e, Φ))
  iintro ⟨%hT, #HR, %E₁, %hE, (H | H | H)⟩
  · ileft
    dsimp only [bindClo]
    icases H with ⟨%ctx, %e₀, %Ψ, %h, H, HK⟩
    iexists ctx, e₀, Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · iapply linkMap_intro hT hE
      isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      iapply linkMap_intro hT hE
      isplitr
      · iexact HR
      · iapply HK
        iexact HΨ
  · iright
    ileft
    dsimp only [weakenClo]
    icases H with ⟨%E₂, %Ψ, %h, H, HK⟩
    iexists E, Ψ
    isplitr
    · ipureintro; exact NSet.Subset.refl E
    isplitl [H]
    · iapply linkMap_intro hT (h.trans hE)
      isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      iapply hST
      iapply fupd_mask_mono (h.trans hE)
      iapply HK
      iexact HΨ
  · iright
    iright
    dsimp only [fupdClo]
    iapply hST
    iapply fupd_mask_mono hE
    iapply fupd_mono (linkMap_intro hT hE)
    iapply fupd_frame_left
    isplitr
    · iexact HR
    · iexact H

/-- The image of the client's weakest precondition under the linking map is the linked family:
a configuration of the client at a smaller mask is one at the larger mask (`gwp_mask_mono`). -/
theorem linkMap_pwp {a : NSet Nm × Expr × (Val → PROP)} :
    linkMap T R (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) a ⊣⊢ linked S d J T R a := by
  obtain ⟨E, e, Φ⟩ := a
  constructor
  · dsimp only [linkMap]
    iintro ⟨%hT, HR, %E₁, %hE, H⟩
    iapply linked_intro hT
    isplitl [HR]
    · iexact HR
    · iapply gwp_mask_mono hE
      iexact H
  · rw [linked_eq]
    iintro ⟨%hT, HR, H⟩
    iapply linkMap_intro hT (NSet.Subset.refl E)
    isplitl [HR]
    · iexact HR
    · iexact H

/-- **Linking.** A weakest precondition against an interface `J` that is monotone in the mask,
over `S`, with the persistent handles `R` of the invariants named in `T`, at a mask `E` that
contains `T`, is a weakest precondition against any residual interface `J'` over `S ∪ T` at the
same mask, provided every operation of `J` at a mask that contains `T` is implemented over
`S ∪ T` at that mask by a weakest precondition against `J'` whose guarded hypothesis is the
linked family (`hlink`). No condition relates `S` and `T`. The implementation may open the
invariants named in `T`; it may return to client code in tail position (`linked_intro`), or run
it under an evaluation context of its own with a continuation (`linked_intro_ctx`), and that
continuation may run client code again in the same way. With `J' = ∅` the result is a closed
program. (`pwp_bot_sim` along `linkMap T R`: a step of the client at a mask below a mask that
contains `T` is a step at the larger mask; an operation is moved to the larger mask by
`Iface.MaskMono` and implemented by `hlink`.) -/
theorem pwp_link [J.MaskMono] [Persistent R]
    (hlink : ∀ E e Φ, NSet.Subset T E →
      R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d J T R) E e Φ)
    (hE : NSet.Subset T E) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ := by
  have hST : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁ E₂ P :=
    fun _ _ _ => fupd_mono_domain (NSet.subset_union_left S T)
  refine (linkMap_intro hE (NSet.Subset.refl E)).trans (Lattice.pi_le_iff_entails.1
    (pwp_bot_sim (ρ := linkMap T R) (F₂ := wpStep (NSet.union S T) d J')
      (clo₂ := wpClo (NSet.union S T) d) (r₂ := ⊥) (g₂ := ⊥) wpStep_monotone wpClo_monotone
      linkMap_galois (fun x => Lattice.pi_le_iff_entails.2 (linkMap_wpClo x))
      fun g' _ hl => ?_) (E, e, Φ))
  have hl' : ∀ a, linkMap T R (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) a ⊢ g' a :=
    Lattice.pi_le_iff_entails.1 hl
  refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
  change iprop(⌜NSet.Subset T E₀⌝ ∗ R ∗ ∃ E₁, ⌜NSet.Subset E₁ E₀⌝ ∗
      wpStep S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E₁, e₀, Φ₀)) ⊢
    gwp (NSet.union S T) d J' ⊥ g' E₀ e₀ Φ₀
  iintro ⟨%hT, #HR, %E₁, %hE₁, H⟩
  icases wpStep_elim $$ H with H
  ihave H := (fupd_mask_mono hE₁).trans (hST _ _ _) $$ H
  imod H
  icases H with (H | H)
  · iapply wpPre_gwp
    iapply wpPre_mono_world hST hE₁ (W := fun a => iprop(R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2))
      (W' := fun a => gwp (NSet.union S T) d J' g' g' a.1 a.2.1 a.2.2)
      (fun _ _ => (linkMap_intro hT hE₁).trans ((hl' _).trans gwp_base))
      (fun _ _ => (linkMap_intro (NSet.subset_union_right S T)
        (NSet.subset_union_left S T)).trans ((hl' _).trans gwp_base))
    iapply wpPre_sep_persistent
    isplitl []
    · iexact HR
    · iexact H
  · iapply gwp_hyp_mono (fun _ => .rfl) fun a => linkMap_pwp.2.trans (hl' a)
    iapply hlink E₀ e₀ Φ₀ hT
    isplitl []
    · iexact HR
    · iapply iface_mask_mono (J := J) (W := fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2)
        (fun _ _ _ _ h => gwp_mask_mono h) hE₁
      iexact H

/-- `pwp_link` for a client at any mask `E`: the result is at the mask `E ∪ T`, to which the
client's weakest precondition is raised first (`gwp_mask_mono`). -/
theorem pwp_link_mask_union [J.MaskMono] [Persistent R]
    (hlink : ∀ E e Φ, NSet.Subset T E →
      R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union S T) d J' (linked S d J T R) E e Φ) :
    R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right (gwp_mask_mono (NSet.subset_union_left E T))).trans
    (pwp_link hlink (NSet.subset_union_right E T))

/-- **The obligation of a call of a linked library**, for any client interface `J`: an operation
of the interface of the call specification `C` (a call under an evaluation context of the
client) at a mask `E` that contains `T`, with the persistent handles `R`, is a weakest
precondition over `S ∪ T` against a composable residual interface `J'` with the linked family as
its hypothesis, provided every call at a mask that contains `T` satisfies its specification over
`S ∪ T` at that mask, for an arbitrary postcondition `Q`, as a weakest precondition whose guarded
hypothesis is the linked family (`hcall`). The evaluation context of the call does not appear in
`hcall`: the client's continuation is put back around the implementation after its first step
(`gwp_bind_guarded`, which needs `J'` composable), and returns to the linked family
(`linked_intro`). It is the part of the obligation `hlink` of `pwp_link` that a call
specification contributes (`CallSpec.pwp_link_call`, `CallSpec.pwp_link_residual_names_le`). -/
theorem CallSpec.iface_pwp_linked {C : CallSpec PROP Nm Expr Val} [J'.Composable] [Persistent R]
    (hcall : ∀ E e Q, NSet.Subset T E →
      R ∗ C.spec (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d J T R) E e Q)
    (hE : NSet.Subset T E) :
    R ∗ C.iface (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
      pwp (NSet.union S T) d J' (linked S d J T R) E e Φ := by
  rw [CallSpec.iface_eq]
  iintro ⟨#HR, %ctx, %e₁, %h, H⟩
  obtain ⟨hctx, rfl⟩ := h
  icases persistent_entails_right (C.not_value _ _ _ _) $$ H with ⟨%hnv, H⟩
  iapply gwp_bind_guarded (J := J') ctx hnv
    (Ψ := fun v => pwp S d J ⊥ E (ctx (ofVal v)) Φ)
  isplitl [H]
  · iapply hcall E e₁ _ hE
    isplitr
    · iexact HR
    · iexact H
  · iintro %v Hv
    iapply gwp_base
    iapply linked_intro hE
    isplitl []
    · iexact HR
    · iexact Hv

/-- **Linking a call specification**: a weakest precondition against the interface of the call
specification `C` over `S`, with the persistent handles `R` of the invariants named in `T`, at a
mask `E` that contains `T`, is a weakest precondition against a composable residual interface
`J'` over `S ∪ T` at the same mask, provided every call at a mask that contains `T` satisfies its
specification over `S ∪ T` at that mask, for an arbitrary postcondition `Q`, as a weakest
precondition whose guarded hypothesis is the linked family (`hcall`). The evaluation context of
the call does not appear (`CallSpec.iface_pwp_linked`). -/
theorem CallSpec.pwp_link_call {C : CallSpec PROP Nm Expr Val} [J'.Composable] [Persistent R]
    (hcall : ∀ E e Q, NSet.Subset T E →
      R ∗ C.spec (fun a => pwp S d C.iface ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d C.iface T R) E e Q)
    (hE : NSet.Subset T E) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ E e Φ :=
  pwp_link (fun _ _ _ hE => CallSpec.iface_pwp_linked hcall hE) hE

/-- `CallSpec.pwp_link_call` for a client at any mask `E`: the result is at the mask `E ∪ T`. -/
theorem CallSpec.pwp_link_call_mask_union {C : CallSpec PROP Nm Expr Val} [J'.Composable]
    [Persistent R]
    (hcall : ∀ E e Q, NSet.Subset T E →
      R ∗ C.spec (fun a => pwp S d C.iface ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        pwp (NSet.union S T) d J' (linked S d C.iface T R) E e Q) :
    R ∗ pwp S d C.iface ⊥ E e Φ ⊢ pwp (NSet.union S T) d J' ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right (gwp_mask_mono (NSet.subset_union_left E T))).trans
    (CallSpec.pwp_link_call hcall (NSet.subset_union_right E T))

end linking

end NoStepIndex

end

module

public import NoStepIndex.ProgramLogic.Level.Compose
public import NoStepIndex.ProgramLogic.Level.Adequacy

/-! # Levels: the judgments of a program proof

A specification of the development has two coordinates: a *level* `b : I` and an *interface*
`J`. The judgment `pwpAt b J X E e Φ` is the weakest precondition over the names of rank below
`b` (the cut `cut b`), against `J`, at the decoder of the development. That decoder is fixed once,
by the instance `LabelGS I B GF U` (`NoStepIndex/Model/Ghost/Labels.lean`): a stratified
interpretation of the names. Like Iris's `Σ`, it is chosen at adequacy, and no rule of
a program proof changes it. This file builds on the composition rules in the tower
(`NoStepIndex/ProgramLogic/Level/Compose.lean`) and on adequacy (`NoStepIndex/ProgramLogic/Level/Adequacy.lean`).

A level is where a specification can be kept: a judgment at the level `b`, against an interface
that preserves fitting at `b`, fits at `b` (`fits_pwpAt`), so it can be stored in an invariant of
rank `b` or handed as a callback to a library of rank `b`. It is then the floor at `b`
(`NoStepIndex/Model/Tower/Floor.lean`) of the judgment at every higher level, against every larger
interface, at every larger mask (`pwpAt_floor`). The rules that are specific to levels:

* one monotonicity rule (`pwpAt_mono`; `pwpAt_sub`, with the containment of the interfaces found
  by instance search): a judgment at a level is one at every higher level, against every larger
  interface, at every larger mask and at every hypothesis;
* invariants of a rank below the level are allocated and opened at the level, with no condition
  on the domain (`invP_alloc_level`, `invP_acc_level`, in
  `NoStepIndex/Model/InvTower/Invariants.lean`, since they mention no program);
* linking: the handles of a library whose invariants have rank `r` implement its calls for
  clients at the level `r` (`CallSpec.ImplementsAt`); a client at the level `r` linked with them
  is a judgment at every level above `r` (`CallSpec.pwpAt_link`; two libraries of rank `r` at
  once, `CallSpec.pwpAt_link_union`); a library implemented for clients at a level `b` above the
  rank of its invariants is linked at `b` itself (`CallSpec.pwpAt_link_same_level`). The general
  form (`CallSpec.pwpAt_link_names`) takes any names `T` below a level `b ≥ r`: the names of
  several invariants, of different ranks, such as a library and the registry that holds the
  handles of its instances (`NoStepIndex/ProgramLogic/Judgment/Licence.lean`);
  `CallSpec.pwpAt_link` is its case `T = nspace r N`, `r < b`. Two libraries at once, with any
  names below `b`: `CallSpec.pwpAt_link_union_names`;
* adequacy: a closed judgment at any level gives safety (`pwpAt_adequacy`), also when it is
  established from the initial resources under a masked update, which may allocate ghost state
  and invariants first (`pwpAt_adequacy_init`).

`pwpAt` is an abbreviation of `pwp (cut b) (dec LabelGS.interp)`, which abbreviates `gwp` at the
empty hypothesis usable at once, so every rule of `gwp` and `pwp` (`gwp_wand`, `pwp_bind`,
`pwp_seq`, the rules of calls, the tactics of `HeapLang/HeapLang.lean`) applies to it as it is.

The generic `pwp S d J X` of `ProgramLogic/Judgment/Judgment.lean` is the raw layer underneath. It serves the
domains that are not cuts (the domain `cut r ∪ T` of an implementation; the closed specifications
of library code, stated over every domain that contains the names of their invariants) and the
metatheory of decoders: the order on worlds (`Model/Inv/WorldOrder.lean`,
`Model/InvTower/WorldOrder.lean`) and the moves of a specification between two interpretations
(`pwp_weaken_cut_dec`, `ProgramLogic/Level/Compose.lean`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Pred Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [LabelGS I B GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]

/-- The weakest precondition at the level `b`, against the interface `J`: over the names of rank
below `b`, at the decoder of the development. -/
abbrev pwpAt (b : I) (J : Iface (IProp I B GF) (IName I) Expr Val)
    (X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) (E : NSet (IName I))
    (e : Expr) (Φ : Val → IProp I B GF) : IProp I B GF :=
  pwp (cut b) (dec LabelGS.interp) J X E e Φ

/-- The handles `R` of the invariants of rank `r` in the namespace `N` implement the calls of `C`
made by clients at the level `r` against `J`, with the residual interface `J'`, in every larger
linking context: `CallSpec.Implements` over the cut at `r`, at the decoder of the development,
with the names `nspace r N`. -/
abbrev CallSpec.ImplementsAt (C : CallSpec (IProp I B GF) (IName I) Expr Val) (r : I)
    (J : Iface (IProp I B GF) (IName I) Expr Val) (N : Name → Prop) (R : IProp I B GF)
    (J' : Iface (IProp I B GF) (IName I) Expr Val) : Prop :=
  C.Implements (cut r) (dec LabelGS.interp) J (nspace r N) R J'

variable {J J' : Iface (IProp I B GF) (IName I) Expr Val}
  {X : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {b b' r : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B GF}

/-! ## Monotonicity and fitting -/

/-- **The rule for levels.** A judgment at a level is one at every higher level, against every
larger interface, at every larger mask and at every hypothesis. -/
theorem pwpAt_mono (h : b ≤ b') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwpAt b J ⊥ E e Φ ⊢ pwpAt b' J' X E' e Φ :=
  pwp_weaken_cut h hJ hE

/-- `pwpAt_mono` for an interface contained in the other, found by instance search. -/
theorem pwpAt_sub [Iface.Sub J J'] (h : b ≤ b') (hE : NSet.Subset E E') :
    pwpAt b J ⊥ E e Φ ⊢ pwpAt b' J' X E' e Φ :=
  pwpAt_mono h Iface.Sub.le hE

/-- A judgment at the level `b`, at the empty hypothesis, against an interface that preserves
fitting at `b`, at a mask inside the cut at `b`, with a postcondition and program parameters that
fit at `b`, fits at `b`: it can be stored in an invariant of rank `b`. -/
theorem fits_pwpAt [J.FitsAt b]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (pwpAt b J ⊥ E e Φ) :=
  fits_pwp_iface hσ hfork hE hΦ

/-! ## Linking at levels -/

variable {N N₁ N₂ : Name → Prop} {C C₁ C₂ : CallSpec (IProp I B GF) (IName I) Expr Val}
  {R R₁ R₂ : IProp I B GF} {T : NSet (IName I)}

/-- **Linking at levels, for any names.** A client at the level `r` against the interface of
`C`, with persistent handles `R` that implement `C` for clients at the level `r` with names `T`
below a level `b ≥ r`, is a judgment at the level `b`, against the composable residual interface
`J'`, at every mask `E'` that contains the client's mask and the names `T`, and at every
hypothesis. The linked domain `cut r ∪ T` is inside `cut b`. The names may be those of several
invariants of different ranks below `b` (a library together with the registry of its
instances), and with `r = b` the library is linked at the client's own level. -/
theorem CallSpec.pwpAt_link_names [J'.Composable] [Persistent R] (h : r ≤ b)
    (hT : NSet.Subset T (cut b))
    (himpl : C.Implements (cut r) (dec LabelGS.interp) C.iface T R J')
    (hE : NSet.Subset (NSet.union E T) E') :
    R ∗ pwpAt r C.iface ⊥ E e Φ ⊢ pwpAt b J' X E' e Φ :=
  (pwp_link_implements himpl).trans <| pwp_weaken
    (.of_subset fun k hk => hk.elim (cut_mono h k) (hT k)) (Iface.le_refl J') hE

/-- **Linking at levels.** A client at the level `r` against the interface of `C`, with persistent
handles `R` that implement `C` for clients at the level `r`, is a judgment at every level `b`
above `r`, against the composable residual interface `J'`, at every mask `E'` that contains the
client's mask and the names of the library, and at every hypothesis. For the client's mask
`cut r` and the mask `cut b`, the condition on the masks is `union_cut_nspace_subset_cut h`. The
case `T = nspace r N`, `r < b` of `CallSpec.pwpAt_link_names`. -/
theorem CallSpec.pwpAt_link [J'.Composable] [Persistent R] (h : r < b)
    (himpl : C.ImplementsAt r C.iface N R J')
    (hE : NSet.Subset (NSet.union E (nspace r N)) E') :
    R ∗ pwpAt r C.iface ⊥ E e Φ ⊢ pwpAt b J' X E' e Φ :=
  pwpAt_link_names (Rank.le_of_lt h) (nspace_subset_cut h) himpl hE

/-- **Linking two libraries at once, for any names.** A client at the level `r` against the union
of the interfaces of `C₁` and `C₂`, with persistent handles `R₁` and `R₂` that implement them for
clients against that union with names `T₁` and `T₂` below a level `b ≥ r`, is a judgment at the
level `b`, against the composable residual interface `J'`, at every mask `E'` that contains the
client's mask and both sets of names, and at every hypothesis. The names may be those of several
invariants of different ranks (two static libraries, each with the registry of its instances);
the two sets need not be disjoint. `CallSpec.pwpAt_link_union` is the case of two namespaces of
the rank `r < b`; `CallSpec.pwpAt_link_names` is the case of one library. -/
theorem CallSpec.pwpAt_link_union_names [J'.Composable] [Persistent R₁] [Persistent R₂]
    {T₁ T₂ : NSet (IName I)} (h : r ≤ b) (hT : NSet.Subset (NSet.union T₁ T₂) (cut b))
    (h₁ : C₁.Implements (cut r) (dec LabelGS.interp) (C₁.iface ∪ C₂.iface) T₁ R₁ J')
    (h₂ : C₂.Implements (cut r) (dec LabelGS.interp) (C₁.iface ∪ C₂.iface) T₂ R₂ J')
    (hE : NSet.Subset (NSet.union E (NSet.union T₁ T₂)) E') :
    iprop(R₁ ∗ R₂) ∗ pwpAt r (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢ pwpAt b J' X E' e Φ :=
  (pwp_link_union h₁ h₂).trans <| pwp_weaken
    (.of_subset fun k hk => hk.elim (cut_mono h k) (hT k)) (Iface.le_refl J') hE

/-- **Linking two libraries of the same rank at once.** A client at the level `r` against the
union of the interfaces of `C₁` and `C₂`, with persistent handles `R₁` and `R₂` that implement
them for clients against that union (so a callback may call both), is a judgment at every level
`b` above `r`. The names of the two libraries are those of one namespace of rank `r`
(`nspace_union`); for the client's mask `cut r` and the mask `cut b`, the condition on the masks
is `union_cut_nspace_subset_cut h`. The case of two namespaces of rank `r` of
`CallSpec.pwpAt_link_union_names`. -/
theorem CallSpec.pwpAt_link_union [J'.Composable] [Persistent R₁] [Persistent R₂] (h : r < b)
    (h₁ : C₁.ImplementsAt r (C₁.iface ∪ C₂.iface) N₁ R₁ J')
    (h₂ : C₂.ImplementsAt r (C₁.iface ∪ C₂.iface) N₂ R₂ J')
    (hE : NSet.Subset (NSet.union E (nspace r fun i => N₁ i ∨ N₂ i)) E') :
    iprop(R₁ ∗ R₂) ∗ pwpAt r (C₁.iface ∪ C₂.iface) ⊥ E e Φ ⊢ pwpAt b J' X E' e Φ := by
  rw [← nspace_union] at hE
  exact pwpAt_link_union_names (Rank.le_of_lt h)
    (fun k hk => hk.elim (nspace_subset_cut h k) (nspace_subset_cut h k)) h₁ h₂ hE

/-- **Linking at the same level.** A client at the level `b` against the interface of `C`, with
persistent handles `R` of invariants of a rank `r` below `b` that implement `C` for clients at
the level `b`, is a judgment at the level `b` itself, at the client's mask, if that mask contains
the names of the library: `CallSpec.pwpAt_link_names` with `r = b` and the names `nspace r N`. -/
theorem CallSpec.pwpAt_link_same_level [J'.Composable] [Persistent R] (h : r < b)
    (himpl : C.Implements (cut b) (dec LabelGS.interp) C.iface (nspace r N) R J')
    (hE : NSet.Subset (nspace r N) E) :
    R ∗ pwpAt b C.iface ⊥ E e Φ ⊢ pwpAt b J' ⊥ E e Φ :=
  pwpAt_link_names (Rank.le_refl b) (nspace_subset_cut h) himpl fun k hk => hk.elim id (hE k)

/-! ## Adequacy -/

/-- **Adequacy at a level, from initial resources.** A closed judgment at any level `b` (against
the empty interface, at the empty hypothesis, at the mask `cut b`) with a pure postcondition `φ`,
established next to the state interpretation of the initial state `σ` under a masked update over
the cut at `b`, from ownership of a valid base `x`, is adequate: every thread of every thread pool
reachable from `([e], σ)` is a value or reducible, and once the main thread is a value `v`, `φ v`
holds. The masked update may allocate the ghost state and the invariants that the program's
specification needs. -/
theorem pwpAt_adequacy_init {x : B} (hx : ✓ x) {σ : State} {φ : Val → Prop}
    (h : (ownBase x : IProp I B GF) ⊢ fupd (cut b) (dec LabelGS.interp) (cut b) (cut b)
      iprop(stateInterp σ ∗ pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))) :
    ∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  pwp_adequacy hx h

/-- **Adequacy at a level.** A closed judgment at any level `b` (against the empty interface, at
the empty hypothesis, at the mask `cut b`) with a pure postcondition `φ`, from ownership of a
valid base `x` that gives the state interpretation of the initial state `σ`, is adequate: every
thread of every thread pool reachable from `([e], σ)` is a value or reducible, and once the main
thread is a value `v`, `φ v` holds. -/
theorem pwpAt_adequacy {x : B} (hx : ✓ x) {σ : State} {φ : Val → Prop}
    (hσ : (ownBase x : IProp I B GF) ⊢ stateInterp σ)
    (h : ⊢ (pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝) : IProp I B GF)) :
    ∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  have h' : iprop(emp) ⊢ (pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝) : IProp I B GF) := h
  exact pwpAt_adequacy_init hx ((hσ.trans (sep_emp.2.trans (sep_mono_right h'))).trans fupd_intro)

end

/-! ## Storage as a floor -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [LabelGS I B GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]

variable {J J' : Iface (IProp I B GF) (IName I) Expr Val} {r b : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B GF}

/-- **A judgment at a level is a floor at every larger world.** Under the conditions of
`fits_pwpAt` (the judgment at the level `r` fits at `r`) and of `pwpAt_mono` (it moves to a
higher level, a larger interface and a larger mask), the judgment at the level `r` is the floor at
`r` of the judgment at every level `b ≥ r`, against every interface `J' ≥ J`, at every mask
`E' ⊇ E`. -/
theorem pwpAt_floor [J.FitsAt (State := State) (Obs := Obs) r]
    (hσ : ∀ σ : State, Fits r (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits r (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (cut r)) (hΦ : ∀ v, Fits r (Φ v))
    (hrb : r ≤ b) (hJ : J ≤ J') (hEE' : NSet.Subset E E') :
    pwpAt r J ⊥ E e Φ ⊢ floor r (pwpAt b J' ⊥ E' e Φ) :=
  floor_intro (fits_pwp_iface hσ hfork hE hΦ) (pwpAt_mono hrb hJ hEE')

end

end NoStepIndex

end

end

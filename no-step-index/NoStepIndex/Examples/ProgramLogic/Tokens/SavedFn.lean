module

public import NoStepIndex.Examples.ProgramLogic.Tokens.Closures

/-! # Functions with their own specification: the table of saved predicates as triples

The closures table of `Examples/ProgramLogic/Tokens/Closures.lean` at its universal table of saved predicates
(`savedPre r`, `savedPost r`, `Examples/ProgramLogic/Tokens/ClosuresSpec.lean`, at the ranks `Nat`): an entry
names two saved predicates, each the floor at a rank `s` below the level `r` of an arbitrary
predicate, chosen when the closure is created. A saved predicate is ghost state of its own
(`Model/Saved/Saved.lean`), named by the rank `s` and a ghost name. Through the table a function
carries its own specification:

    isFn s γ f Φ Ψ := ∃ k₁ k₂, fnTok γ f (savedEntry (s, k₁) (s, k₂)) ∗
                        savedPred noLabelDec s k₁ (fun b => floor s (Φ b)) ∗
                        savedPred noLabelDec s k₂ (fun b => floor s (Ψ b))

for arbitrary predicates `Φ Ψ : Val → FProp Nat B GF`: no rank is asked of them, since what is saved
is their floor at `s`, which fits at `s` whatever they are (`Model/Tower/Floor.lean`). A saved
predicate of rank `s` holds a floor at `s` as a proposition of lower rank (a native label), so
the saved predicates of the table need no signature of names and are read by `noLabelDec`.
`isFn s γ f Φ Ψ` is the persistent triple `{floor s (Φ a)} f a {v. floor s (Ψ (a, v))}`:
persistent, of the rank `s + 1` whatever the code of `f` and whatever `Φ` and `Ψ`
(`hasRank_isFn`). The table is fixed once
(`fnIface r γ (savedPre r) (savedPost r)`); no rule below names another function's
specification. The floors are on both sides of the body's judgment as well: a body that is
given only `Φ a` could not pass it on to a function whose precondition is the floor of `Φ a`
(the wrapper of `Examples/ProgramLogic/Tokens/Submit.lean`, generic in `Φ`). The rules hold at
any base `B` with a heap and a registry of values (the setting of
`Examples/ProgramLogic/Tokens/ClosuresSpec.lean`), and in any world that has saved predicates.

**The floor costs nothing in a client.** A hypothesis `floor s P` is used as `P`: destructed by
`icases`, given to a rule that takes `P` (`gwp_load $$ H`), closed by `iexact`. A hypothesis that
fits at `s` proves its own floor by `iexact` (`fromAssumption_into_floor`), whatever else is in
the context, and a goal `floor s P` is built as `P` is (`iexists`, `isplit`, `ileft`, `iright`,
`ipureintro`, `itrivial` work under the floor: `fromExists_floor` and the instances next to it in
`Model/Tower/Floor.lean`). So a client with a precondition that fits at `s` writes no rank and no
rewriting (the example after `savedPre_intro`; `Examples/ProgramLogic/Tokens/TokenQueueSaved.lean`).

## What is shown

* `isFn`, `isFn_persistent`, `hasRank_isFn`.
* `isFn_create`: creation, at the level `r` above `s`, with the body proved from `isFn` of the
  function itself and the floor of `Φ a`, to the floor of `Ψ (a, v)`
  (`Closures.pwpAt_fn_create_saved`).
* `isFn_call`: the call, at a mask that contains `cut r`, from the floor of `Φ a`, returning the
  floor of `Ψ (a, v)` (`Closures.pwp_fn_call_saved`).
* `savedPre_mono`, `hasRank_savedPre`, `savedPre_intro`: what a data structure that stores tokens
  with the preconditions `savedPre s₀` needs: they are preconditions at every bound `r ≥ s₀`, they
  have the rank `s₀`, and `isFn` with the floor of `Φ a` gives a token with one, when `s < s₀`.
* `fn_adequacy_saved`: adequacy at the base `FBase`, in the world `SavedGF` of invariants and
  saved predicates over values, with no names (`Closures.fn_adequacy_of_invGS` at the interpretation
  `noLabelDec`); the client is proved for every instance `LabelGS` of that world. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace SavedFn
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State Binder)
open ToVal (ofVal)
open HeapLangNotation
open Closures (FBase FProp Cfg FIface fnTok fnIface savedEntry savedPre savedPost tableFits_saved
  pwp_fn_call_saved pwpAt_fn_create_saved fn_adequacy_of_invGS)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]
  [GhostIn (GNamed (Over NoLabels (SavedPredF Val))) GF]

/-! ## Functions with their own specification -/

section Defs

/-- The function `f` is registered in the table `γ` of saved predicates with the precondition
`Φ` and the postcondition `Ψ` (over the pairs `(a, v)`), stored as their floors at the rank `s`:
the persistent triple `{floor s (Φ a)} f a {v. floor s (Ψ (a, v))}`, whose rank depends neither
on the code of `f` nor on `Φ` and `Ψ`. -/
def isFn (s γ : Nat) (f : Val) (Φ Ψ : Val → FProp Nat B GF) : FProp Nat B GF :=
  iprop(∃ k₁ k₂ : GName, fnTok γ f (savedEntry (s, k₁) (s, k₂)) ∗
    savedPred noLabelDec s k₁ (fun b => floor s (Φ b)) ∗
      savedPred noLabelDec s k₂ (fun b => floor s (Ψ b)))

variable {s γ : Nat} {f : Val} {Φ Ψ : Val → FProp Nat B GF}

omit [HeapIn Loc (Option Val) B] in
/-- `isFn`, unfolded. -/
theorem isFn_eq : isFn s γ f Φ Ψ =
    iprop(∃ k₁ k₂ : GName, fnTok γ f (savedEntry (s, k₁) (s, k₂)) ∗
      savedPred noLabelDec s k₁ (fun b => floor s (Φ b)) ∗
        savedPred noLabelDec s k₂ (fun b => floor s (Ψ b))) :=
  rfl

/-- `isFn` is persistent: a token and two saved predicates. -/
instance isFn_persistent : Persistent (isFn s γ f Φ Ψ) := by
  rw [isFn_eq]; infer_instance

omit [HeapIn Loc (Option Val) B] in
/-- `isFn` fits at `s + 1`: the token has rank zero, and a saved predicate of rank `s` has rank
`s + 1`, whatever `Φ` and `Ψ` are. -/
theorem fits_isFn : Fits (Rank.succ s) (isFn s γ f Φ Ψ) := by
  rw [isFn_eq]; exact HasRank.fits

/-- The rank of `isFn` is `s + 1` (computed through `RankEq`, so that it is found under a
binder). -/
instance hasRank_isFn {t : Nat} [e : RankEq (Rank.succ s) t] : HasRank (isFn s γ f Φ Ψ) t :=
  ⟨e.eq ▸ fits_isFn⟩

end Defs

/-! ## The rules -/

section Rules

variable {s r γ : Nat} {Φ Ψ : Val → FProp Nat B GF}

/-- **Creation with its own specification**: at the level `r` above `s`, against an ambient
interface that contains the table of saved predicates, at any mask and any coinduction
hypothesis, the closure expression `rec f y := body` is registered with `Φ` and `Ψ`, given the
body at every argument `a` from `isFn` of the function itself and the floor of `Φ a` to the floor
of `Ψ (a, v)`, persistently. The two saved predicates of rank `s` are allocated by a basic
update. -/
theorem isFn_create [LabelGS Nat B GF U] {J : FIface Nat B GF}
    [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J]
    {X : Cfg Nat B GF → FProp Nat B GF} {E : NSet (IName Nat)}
    {f y : Binder} {body : Exp} {Φ' : Val → FProp Nat B GF} (hs : s < r) :
    iprop((□ ∀ a, isFn s γ (Val.rec_ f y body) Φ Ψ -∗ floor s (Φ a) -∗
          pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a)
            (fun v => floor s (Ψ hl_val((&a, &v))))) ∗
        (isFn s γ (Val.rec_ f y body) Φ Ψ -∗ Φ' (Val.rec_ f y body))) ⊢
      pwpAt r J X E (Exp.rec_ f y body) Φ' := by
  iintro ⟨#Hbody, HΦ'⟩
  iapply pwpAt_fn_create_saved (γ := γ) (Φ := Φ) (Ψ := Ψ) hs
  iintro %k₁ %k₂ #H1 #H2
  ihave #Hf : □ ∀ g, fnTok γ g (savedEntry (s, k₁) (s, k₂)) -∗ isFn s γ g Φ Ψ $$ []
  · iintro !> %g #Htok
    rw [isFn_eq (f := g)]
    iexists k₁, k₂
    isplitr
    · iexact Htok
    isplitr
    · iexact H1
    · iexact H2
  isplitr [HΦ']
  · iintro !> %a #Htok HP
    iapply Hbody $$ [] HP
    iapply Hf $$ Htok
  · iintro #Htok
    iapply HΦ'
    iapply Hf $$ Htok

/-- **The call of a function with its own specification**: against an ambient interface that
contains the table of saved predicates, at a mask that contains `cut r` and any coinduction
hypothesis, from `isFn` and the floor of `Φ a`, the application `fv a` returns a value `v` with
the floor of `Ψ (a, v)`. -/
theorem isFn_call {S : NSet (IName Nat)} {d : Label Nat B GF U → FProp Nat B GF}
    {J : FIface Nat B GF} [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J]
    {X : Cfg Nat B GF → FProp Nat B GF} {E : NSet (IName Nat)} {Φ' : Val → FProp Nat B GF}
    {fv a : Val}
    (hs : s < r) (hE : NSet.Subset (cut r) E) :
    iprop(isFn s γ fv Φ Ψ ∗ floor s (Φ a) ∗ (∀ v, floor s (Ψ hl_val((&a, &v))) -∗ Φ' v)) ⊢
      pwp S d J X E hl(v(&fv) v(&a)) Φ' := by
  rw [isFn_eq]
  iintro ⟨⟨%k₁, %k₂, #Htok, #H1, #H2⟩, HP, HΦ'⟩
  iapply pwp_fn_call_saved (γ := γ) (Φ := Φ) (Ψ := Ψ) hs hE
  isplitr
  · iexact Htok
  isplitr
  · iexact H1
  isplitr
  · iexact H2
  isplitl [HP]
  · iexact HP
  · iexact HΦ'

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- The preconditions of the table at a bound `s₀` are preconditions at every bound `r ≥ s₀`. -/
theorem savedPre_mono {s₀ : Nat} (h : s₀ ≤ r) {x a : Val} :
    savedPre (B := B) (GF := GF) s₀ x a ⊢ savedPre r x a := by
  unfold savedPre
  exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono_left (pure_mono fun h' => ⟨Nat.lt_of_lt_of_le h'.1 h, h'.2⟩)

/-- The preconditions of the table at the bound `s₀` have the rank `s₀` (`tableFits_saved`). -/
instance hasRank_savedPre (s₀ : Nat) (x a : Val) :
    HasRank (savedPre (B := B) (GF := GF) s₀ x a) s₀ :=
  ⟨(tableFits_saved (B := B) (GF := GF) s₀).fits_pre x a⟩

omit [HeapIn Loc (Option Val) B] in
/-- A function with its own specification and the floor of its precondition `Φ a` give a token
of the table with a precondition of the table at every bound `s₀` above `s`. -/
theorem savedPre_intro {s₀ : Nat} {f a : Val} (hs : s < s₀) :
    iprop(isFn s γ f Φ Ψ ∗ floor s (Φ a)) ⊢ iprop(∃ x, fnTok γ f x ∗ savedPre s₀ x a) := by
  rw [isFn_eq]
  iintro ⟨⟨%k₁, %k₂, #Htok, #H1, -⟩, HP⟩
  iexists savedEntry (s, k₁) (s, k₂)
  isplitr
  · iexact Htok
  unfold savedPre
  iexists s, k₁, k₂, Φ
  isplitr
  · ipureintro; exact ⟨hs, rfl⟩
  isplitr
  · iexact H1
  · iexact HP

/-- **The floor costs nothing in a client.** A call of a function whose specification is the
cell `l`, holding `0` before and `1` after: the precondition `floor 0 (l ↦ #0)` is given by
`iexact` from the points-to, with a handle of rank `1` in the context, and the returned
`floor 0 (l ↦ #1)` is loaded from as the points-to it is. -/
example {S : NSet (IName Nat)} {d : Label Nat B GF U → FProp Nat B GF} {J : FIface Nat B GF}
    [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J] {X : Cfg Nat B GF → FProp Nat B GF}
    {E : NSet (IName Nat)} (hr : 0 < r) (hE : NSet.Subset (cut r) E) {fv : Val} {l : Loc} :
    iprop(isFn 0 γ fv (fun _ => l ↦ hl_val(#0)) (fun _ => l ↦ hl_val(#1)) ∗ l ↦ hl_val(#0)) ⊢
      pwp S d J X E hl(v(&fv) #(); !#l) (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  iintro ⟨#Hf, Hl⟩
  iapply pwp_seq
  iapply isFn_call (γ := γ) hr hE
  isplitr
  · iexact Hf
  isplitl [Hl]
  · iexact Hl
  iintro %v Hl
  iapply gwp_load $$ Hl
  iintro -
  ipureintro; rfl

end Rules

/-! ## Adequacy in a world with saved predicates -/

/-- The world of the clients of the table of saved predicates: the ghost state of invariants and
that of saved predicates over values, both with no names. Instance search finds each component
(`InvIn SavedGF NoLabels`, `GhostIn (GNamed (Over NoLabels (SavedPredF Val))) SavedGF`). -/
abbrev SavedGF : Type → Type :=
  GProd (Over NoLabels RegF) (GNamed (Over NoLabels (SavedPredF Val)))

/-- **Adequacy for the clients of the table of saved predicates.** At the base `FBase`, at the
ranks `Nat`, in the world `SavedGF` of invariants and saved predicates with no names, a client at a
level `r` against the interface of the table of saved predicates (registry `0`), proved for every
instance `LabelGS` of that world, with a pure postcondition `φ`, run from the empty heap: no thread
of any reachable configuration is stuck, and a value returned by the main thread satisfies `φ`
(`Closures.fn_adequacy_of_invGS` at the interpretation `noLabelDec`). -/
theorem fn_adequacy_saved {r : Nat} {e : Exp} {φ : Val → Prop}
    (h : ∀ [LabelGS Nat FBase SavedGF NoLabels],
      ⊢ pwpAt r (fnIface r 0 (savedPre (B := FBase) (GF := SavedGF) r) (savedPost r)) ⊥ (cut r) e
        (fun v => iprop(⌜φ v⌝)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : LabelGS Nat FBase SavedGF NoLabels := ⟨noLabelDec (GF := SavedGF)⟩
  fn_adequacy_of_invGS (GF := SavedGF) (U := NoLabels) _ _ h es' σ' hsteps

end SavedFn
end NoStepIndex

end

end

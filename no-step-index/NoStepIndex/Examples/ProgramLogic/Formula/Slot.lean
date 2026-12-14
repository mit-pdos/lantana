import NoStepIndex.Examples.ProgramLogic.Formula.Positions

/-! # A slot: a resource deposited into an invariant and withdrawn once

A slot is an invariant around a flag `l` and a code `p`: the flag `true` with what `p` means, or
the flag `false` (`slot l p`, a code of the HeapLang world of the formula language,
`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`, whose meaning is stated from the meaning
`p.pred` of `p`). What `p` means is deposited with the flag `true` (`store`), and withdrawn once
by an atomic exchange of the flag with `false` (`take`): the only persistent resource is the
handle of the invariant, and the content is not duplicated.

The content is the wrapper of `NoStepIndex/Examples/ProgramLogic/Formula/Positions.lean`, in one
of two forms.

* **The wand between claims** (`wandCode`), a code with two call leaves, deposited from the
  cell by the proof through claims (`store_wand`, `Positions.wrapper_known`). Once withdrawn, it is
  a wand between known claims; its output runs given anything that gives its input
  (`Claims.mixed_elim`). A call that opens no invariant (`isolated f`: the plain weakest
  precondition of `f #()` over the empty domain) gives the known claim of `f`, over a smaller
  world that every global world extends (`Claims.known_of_subWorld`, `known_of_isolated`). So the
  withdrawn wand turns such a call into the weakest precondition of the wrapper at what is known
  (`take_wand`).
* **The cell itself**, a native leaf (`pt x f`), deposited as it is (`store_cell`). Once
  withdrawn, it keeps the implementation of the wrapper, and gives the wand between plain
  weakest preconditions at what is known, from any input (`take_cell`, `Positions.wrapper_wp`).

| Statement | Here |
|---|---|
| the content of a slot, and its code | `content`, `slot` |
| deposit into the slot | `store` |
| withdraw from the slot, once | `result`, `take` |
| a call that opens no invariant gives a known claim | `isolated`, `known_of_isolated` |
| deposit and withdraw the wand between claims of the wrapper | `store_wand`, `take_wand` |
| deposit and withdraw the cell of the wrapper | `store_cell`, `take_cell` | -/

noncomputable section

namespace NoStepIndex
namespace FormulaWorld
namespace Slot
open Formula
open Positions (plain task wrapper wandCode wrapper_known wrapper_wp)
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals

/-! ## The slot -/

/-- The content of the slot `l` around `P` at the knowledge `G`: the flag `true` with `P G`, or
the flag `false`. -/
abbrev content (l : Loc) (P : Know → Logic) (G : Know) : Logic :=
  iprop((l ↦ hl_val(#true) ∗ P G) ∨ l ↦ hl_val(#false))

/-- **The code of a slot** around the code `p`: two native leaves for the flag. Its meaning is
stated: the content of the slot around the meaning of `p`. -/
abbrev slot (l : Loc) (p : Encoded level) : Encoded level :=
  (((pt l hl_val(#true)).sep p).disj (pt l hl_val(#false))).stated (content l p.pred)

/-- The result of a withdrawal: `#true` with `R`, or `#false`. -/
abbrev result (R : Logic) (v : Val) : Logic :=
  iprop((⌜v = hl_val(#true)⌝ ∗ R) ∨ ⌜v = hl_val(#false)⌝)

/-- **Deposit into the slot**: the flag `true`, and `F`, which gives the meaning of `p` at what is
known, allocate the invariant of the slot (`Encoded.inv_alloc`). -/
theorem store (l : Loc) (p : Encoded level) {F : Logic} (put : F ⊢ p.pred known)
    {E : NSet (IName Ordinal.{0})} :
    l ↦ hl_val(#true) ∗ F ⊢ fupd domain (claims.dec known) E E ((slot l p).handle NSet.univ) :=
  ((sep_mono_right put).trans or_intro_l).trans
    ((slot l p).inv_alloc level.global_known NSet.infinite_univ)

/-- **Withdraw from the slot, once**: exchange the flag with `false`, in the invariant
(`Encoded.inv_acc`). If the flag was `true`, the content comes out, and `R` with it; the slot is
closed empty. -/
theorem take (l : Loc) (p : Encoded level) {R : Logic} (get : p.pred known ⊢ R) :
    (slot l p).handle NSet.univ ⊢ wp full hl(xchg(#l, #false)) (result R) := by
  show _ ⊢ pwp domain (claims.dec known) ∅ ⊥ domain _ _
  iintro #H
  imod (slot l p).inv_acc level.global_known (sub _) $$ H with ⟨(⟨Hl, HP⟩ | Hl), Hclose⟩
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iright
      iexact Hl
    imodintro
    ileft
    isplitr
    · ipureintro; rfl
    · iapply get
      iexact HP
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iright
      iexact Hl
    imodintro
    iright
    ipureintro; rfl

/-! ## A call that opens no invariant -/

/-- The postcondition `True`, as a family of codes. -/
abbrev success : Val → Encoded level := fun _ => Encoded.fact True

/-- A call of `f` that opens no invariant: the plain weakest precondition of `f #()` over the
empty domain, at the empty mask, with the postcondition `True`. -/
abbrev isolated (f : Val) : Logic :=
  pwp NSet.empty (claims.dec known) ∅ ⊥ NSet.empty hl(v(&f) #()) (fun _ => iprop(⌜True⌝))

/-- **A call that opens no invariant gives a known claim**: every global world extends the empty
one (`Claims.known_of_subWorld`). -/
theorem known_of_isolated (f : Val) : isolated f ⊢ known (task f success) :=
  Claims.known_of_subWorld claims (c := task f success) (S₀ := NSet.empty) (E := NSet.empty)
    (fun _ _ => SubWorld.of_subset_decAgree (NSet.empty_subset _) fun _ _ hk _ => hk.elim)
    (NSet.empty_subset _) (fun _ _ _ => .rfl)

/-! ## The wrapper in the slot -/

variable (l x : Loc) (f : Val)

/-- **Deposit the wand between claims of the wrapper**, from the flag and the cell
(`Positions.wrapper_known`). -/
theorem store_wand {E : NSet (IName Ordinal.{0})} :
    l ↦ hl_val(#true) ∗ x ↦ f ⊢ fupd domain (claims.dec known) E E
      ((slot l (wandCode (task f success) (wrapper x success))).handle NSet.univ) :=
  store l _ (wrapper_known x f success)

/-- **Withdraw the wand between claims**: it turns a call of `f` that opens no invariant into the
weakest precondition of the wrapper at what is known (`Claims.mixed_elim`,
`known_of_isolated`). -/
theorem take_wand :
    (slot l (wandCode (task f success) (wrapper x success))).handle NSet.univ ⊢
      wp full hl(xchg(#l, #false)) (result iprop(isolated f -∗ plain (wrapper x success))) :=
  take l _ (Claims.mixed_elim (A := claims) (known_of_isolated f))

/-- **Deposit the cell of the wrapper**, a native leaf, as it is. -/
theorem store_cell {E : NSet (IName Ordinal.{0})} :
    l ↦ hl_val(#true) ∗ x ↦ f ⊢ fupd domain (claims.dec known) E E
      ((slot l (pt x f)).handle NSet.univ) :=
  store l (pt x f) .rfl

/-- **Withdraw the cell**: it keeps the implementation of the wrapper, and gives the wand between
plain weakest preconditions at what is known (`Positions.wrapper_wp`). -/
theorem take_cell :
    (slot l (pt x f)).handle NSet.univ ⊢
      wp full hl(xchg(#l, #false))
        (result iprop(plain (task f success) -∗ plain (wrapper x success))) :=
  take l _ (wrapper_wp x f success)

end Slot
end FormulaWorld
end NoStepIndex

end

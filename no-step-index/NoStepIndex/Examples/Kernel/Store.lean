import NoStepIndex.Examples.Kernel.Rules
import NoStepIndex.Tower.FitsTac
import NoStepIndex.Tower.Invariants

/-! # A context store for the machine's context switch

A thread of the machine of `Examples/Kernel/Machine.lean` that switches contexts (by the `swtch`
instruction, `mem[a0] := ra; ra := mem[t0]; pc := mem[t0]`, or by a routine of several
instructions with the same effect) parks its own continuation in the save cell `mem[a0]` and
resumes the context whose save cell is `mem[t0]`. With step-indexing the parked continuation is a
guarded recursive predicate holding a weakest precondition. Here it is stored natively, in one
invariant of rank `b`: the *store*.

**The interface.** Thread code is verified over the cut at `b` (`S := cut b`) by the weakest
precondition (`Program/WeakestPre.lean`) against the interface of the store, at the empty
hypothesis, `kwp b D P Sw cs Pay := pwp (cut b) (dec D) (storeIface b D P Sw cs Pay) ⊥`. The
interface is parameterized by the *switch points* `Sw : Nat → Prop`, the addresses where a thread
switches; what code is there is not part of it. `storeIface` has three operations:

* `swtchSpec`, the switch of hart `h` at a switch point `asw` (`Sw asw`), at any mask that
  contains `cut b`, from the context `old` to the context `new` (both in the list `cs` of
  contexts; a context `c` is the address of its save cell `Cell.mem c`). The caller gives its
  registers, its own save cell, the token `tokB old` ("the running code is `old`"), the token
  `tokA new` (the right to resume `new`), a wand that builds the *payload* `Pay new h` for the
  target from what the caller still has and the token `tokA old` it gets back, and its own
  continuation, an *opaque* wand into the family of continuations `W` at the mask `cut b`, to be
  resumed at its return address `aret` on any hart `h'` with the payload `Pay old h'`. Nothing is
  assumed about the target's code.
* `depositSpec`, for code that creates a context (a fork): a ghost-only operation that parks the
  continuation `resume W c a` of a new context `c` with its save cell and `tokB c`, in exchange
  for `tokA c`, followed by an ordinary step.
* `withdrawSpec`, for code that reuses the slot of a context that will not be resumed (a process
  that has exited): a ghost-only operation that, for `tokA c`, takes the save cell of the parked
  context `c` and `tokB c` out of the store and drops its continuation, followed by an ordinary
  step. What it returns is what a deposit for a new context needs.

**The store** (`store`, at rank `b`, in the namespace `N`, `T := nspace b N`): for each context
`c` of `cs`, `slot c`: either the parked record of `c` (its save cell holding the address `a` of
its continuation, `resume` at `a` into `kwp`) with `tokB c`, or `tokA c`. The two tokens are
exclusive ghost cells (`Cell.ghost (2 c)`, `Cell.ghost (2 c + 1)`, which no instruction touches):
resuming `c` with `tokA c` finds the record and `tokB c` and leaves `tokA c`; depositing with
`tokB c` finds `tokA c` and leaves the record and `tokB c`. A switch does both at once
(`slots_exchange`). The record fits at `b` because `kwp` does (`fits_pwp_bot`, with the interface
preserving fitting, `fits_storeIface`) and the payloads do (`PayFits`); so the store has rank `b`
(`hasRank_store`).

**Composability.** The interface is composable (`composable_storeIface`): every evaluation
context of the machine is the identity (`context_eq`), there are no values, and each operation
is monotone in the mask (the switch only asks for a mask that contains `cut b`). Composability
is what the fitting of `kwp` uses (`fits_pwp_bot`); linking uses only the monotonicity in the
mask (`pwp_link`). Bind, the rules of consequence and joint monotonicity hold against every
interface: a thread's specification holds at any larger mask and over any larger domain
(`kwp_mono_world`).

**Linking.** Every operation at a mask that contains `T` is implemented by real steps over
`S ∪ T` at that mask (`storeIface_linked`, the hypothesis of `pwp_link`). The deposit and the
withdrawal swap the tokens around an ordinary step (`deposit_linked`, `withdraw_linked`), for
every `Sw`. The switch depends on the code at the switch points, so its implementation is a
hypothesis (`SwtchLinked`); `store_wp` takes it: the store's handle and `kwp` over `S` at the
mask `S` give a weakest precondition against the empty interface at the empty hypothesis over
`S ∪ T` at the mask `S ∪ T`, for every thread (`run h` and `boot`), to which `pwp_adequacy`
applies. The `swtch` instruction is one implementation, at the switch points `IsSwtch P`
(`swtch_linked`, `store_wp_swtch`): the machine rule of `swtch` with the store opened around the
step, in which the target's record is taken out with `tokA new` and the caller's continuation is
deposited as the record of `old` in exchange for `tokA old` (`slots_exchange`); the store is
closed, the payload is built and the target's continuation, at `cut b`, is resumed at the
caller's mask (`gwp_mask_mono`), landing in the linked family. A routine of three instructions is
another (`Examples/Kernel/SwtchRoutine.lean`).

**The client rules.** `step_swtch_iface` (the switch, at a switch point), `step_deposit_iface`
(the deposit) and `step_withdraw_iface` (the withdrawal), in the style of `Rules.lean`, for any
pair `(V, W)` with `hsw : ∀ a, swtchSpec V a ⊢ W a` (resp. `hdep`, `hwd`); the two pairs that
matter are `(kwp, kwp)` (`kwp_hstep`, `kwp_hsw`, `kwp_hdep`, `kwp_hwd`) and `(X ∨ pwp X, pwp X)`
(`pwp_hstep` of `Rules.lean`, `pwp_hsw`, `pwp_hdep`, `pwp_hwd`). Code with a loop of its own, whose
specification must serve callers at every hypothesis, is stated at the pair `(gwp g g, gwp r g)`
(`gwp_hstep` of `Rules.lean`, `gwp_hsw`), of which `(kwp, kwp)` is the instance at `⊥`
(`Examples/Kernel/LockSched.lean`).

Everything is generic in the rank type `I`, the rank `b`, the interpretation `D` of the
application labels (stratified), the program `P`, the switch points `Sw`, the contexts `cs` and
the payloads `Pay`. All postconditions are equal, since there are no values (`post_eq`); the
record uses `post0`. -/

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The setting -/

/-- The base algebra of the kernels: the heap of machine cells, and no further ghost state. -/
abbrev KBase : Type := HeapCam Cell Nat × Unit

/-- The propositions of the kernels: the tower at the ranks `I` over the heap of machine cells,
with the application labels `U`. -/
abbrev KProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I KBase U

/-- A configuration of a weakest precondition of the machine running `P`: a mask, a thread, a
postcondition. -/
abbrev KCfg (I : Type) [Rank I] (U : Type → Type) (P : Program) : Type :=
  NSet (IName I) × MExpr P × (Empty → KProp I U)

variable {I : Type} [Rank I] {U : Type → Type}

/-- The postcondition used in the records. -/
abbrev post0 : Empty → KProp I U := fun _ => iprop(True)

/-- There are no values, so every postcondition is `post0`. -/
theorem post_eq (Φ : Empty → KProp I U) : Φ = post0 := funext fun v => nomatch v

/-! ## Tokens -/

/-- `tokA c`: the right to resume the context `c` (the ghost cell `2 c`). -/
abbrev tokA (c : Nat) : KProp I U := Cell.ghost (2 * c) ↦ₘ 0

/-- `tokB c`: the running code is the context `c` (the ghost cell `2 c + 1`). -/
abbrev tokB (c : Nat) : KProp I U := Cell.ghost (2 * c + 1) ↦ₘ 0

/-- `tokA c` is exclusive. -/
theorem tokA_exclusive (c : Nat) : tokA (I := I) (U := U) c ∗ tokA c ⊢ False :=
  HeapG.pointsTo_exclusive

/-- `tokB c` is exclusive. -/
theorem tokB_exclusive (c : Nat) : tokB (I := I) (U := U) c ∗ tokB c ⊢ False :=
  HeapG.pointsTo_exclusive

/-! ## The interface -/

section defs

variable (b : I) (D : (r : I) → U (Carrier KBase U r) → KProp I U) (P : Program)
  (Sw : Nat → Prop) (cs : List Nat) (Pay : Nat → Nat → KProp I U)

/-- The continuation of the context `c`, resumed at the address `a`, in the family `W`: on any
hart `h`, from the program counter and `ra` at `a`, the save cell of `c` (holding `a`), the token
`tokB c` and the payload `Pay c h`, the configuration of hart `h` at the mask `cut b` is in
`W`. -/
abbrev resume (W : KCfg I U P → KProp I U) (c a : Nat) : KProp I U :=
  iprop(∀ h, Cell.pc h ↦ₘ a -∗ Cell.reg h .ra ↦ₘ a -∗ Cell.mem c ↦ₘ a -∗ tokB c -∗ Pay c h -∗
    W (cut b, .run h, post0))

/-- The switch operation at the switch points `Sw`: hart `h`, at a mask that contains `cut b`, is
at a switch point `asw` (`Sw asw`), from the context `old` (in `a0`) to the context `new` (in
`t0`), both in `cs`, with the return address `aret` in `ra`; it holds its save cell, `tokB old`
and `tokA new`, a wand that builds the target's payload `Pay new h` from what it still has and
`tokA old`, and its own continuation, opaque, in `W` at the mask `cut b` (the mask of a parked
continuation). What code is at a switch point is not said: that is the business of an
implementation of the switch (`SwtchLinked`). -/
def swtchSpec (W : KCfg I U P → KProp I U) (a : KCfg I U P) : KProp I U :=
  iprop(∃ h asw old new aret : Nat,
    ⌜a.2.1 = .run h ∧ NSet.Subset (cut b) a.1 ∧ Sw asw ∧ old ∈ cs ∧ new ∈ cs⌝ ∗
    Cell.pc h ↦ₘ asw ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .a0 ↦ₘ old ∗ Cell.reg h .t0 ↦ₘ new ∗
    Cell.reg h .ra ↦ₘ aret ∗ (∃ v, Cell.mem old ↦ₘ v) ∗ tokB old ∗ tokA new ∗
    (Cell.ie h ↦ₘ 0 -∗ Cell.reg h .a0 ↦ₘ old -∗ Cell.reg h .t0 ↦ₘ new -∗ tokA old -∗
      Pay new h) ∗
    ∀ h', Cell.pc h' ↦ₘ aret -∗ Cell.reg h' .ra ↦ₘ aret -∗ Cell.mem old ↦ₘ aret -∗ tokB old -∗
      Pay old h' -∗ W (cut b, .run h', a.2.2))

/-- The deposit operation: the continuation `resume W c ad` of a context `c`
of `cs`, with its save cell holding `ad` and `tokB c`, is parked in exchange for `tokA c`, and an
ordinary step follows. -/
def depositSpec (W : KCfg I U P → KProp I U) (a : KCfg I U P) : KProp I U :=
  iprop(∃ c ad : Nat, ⌜c ∈ cs⌝ ∗ Cell.mem c ↦ₘ ad ∗ tokB c ∗ resume b P Pay W c ad ∗
    (tokA c -∗ wpPre (cut b) (dec D) W a))

/-- The withdrawal operation: for `tokA c`, the save cell of the parked context `c` of `cs` and
`tokB c` are taken out of the store, its continuation is dropped, and an ordinary step follows.
The family occurs only in that step: the continuation taken out is not handed to the caller. -/
def withdrawSpec (W : KCfg I U P → KProp I U) (a : KCfg I U P) : KProp I U :=
  iprop(∃ c : Nat, ⌜c ∈ cs⌝ ∗ tokA c ∗
    ((∃ v, Cell.mem c ↦ₘ v) -∗ tokB c -∗ wpPre (cut b) (dec D) W a))

end defs

section mono

variable {b : I} {D : (r : I) → U (Carrier KBase U r) → KProp I U} {P : Program}
  {Sw : Nat → Prop} {cs : List Nat} {Pay : Nat → Nat → KProp I U}

/-- The continuation of a context is monotone in the family. -/
theorem resume_mono {X Y : KCfg I U P → KProp I U} (h : ∀ a, X a ⊢ Y a) {c a : Nat} :
    resume b P Pay X c a ⊢ resume b P Pay Y c a :=
  forall_mono fun _ => wand_mono_right <| wand_mono_right <| wand_mono_right <|
    wand_mono_right <| wand_mono_right (h _)

/-- The switch is monotone in the family: it occurs only in the caller's continuation. -/
theorem swtchSpec_mono : Mono (swtchSpec b P Sw cs Pay) := by
  intro X Y h a
  unfold swtchSpec
  repeat' first
    | exact h _
    | refine exists_mono fun _ => ?_
    | refine forall_mono fun _ => ?_
    | refine sep_mono_right ?_
    | refine wand_mono_right ?_

/-- The deposit is monotone in the family. -/
theorem depositSpec_mono : Mono (depositSpec b D P cs Pay) := fun _ _ h _ =>
  exists_mono fun _ => exists_mono fun _ => sep_mono_right <| sep_mono_right <| sep_mono_right <|
    sep_mono (resume_mono h) (wand_mono_right (wpPre_mono h _))

/-- The withdrawal is monotone in the family. -/
theorem withdrawSpec_mono : Mono (withdrawSpec b D P cs) := fun _ _ h _ =>
  exists_mono fun _ => sep_mono_right <| sep_mono_right <| wand_mono_right <|
    wand_mono_right (wpPre_mono h _)

end mono

section defs

variable (b : I) (D : (r : I) → U (Carrier KBase U r) → KProp I U) (P : Program)
  (Sw : Nat → Prop) (cs : List Nat) (Pay : Nat → Nat → KProp I U)

/-- The interface of the store at the switch points `Sw`: a switch, a deposit or a withdrawal. -/
def storeIface : Iface (KProp I U) (IName I) (MExpr P) Empty where
  op W a :=
    iprop(swtchSpec b P Sw cs Pay W a ∨ depositSpec b D P cs Pay W a ∨ withdrawSpec b D P cs W a)
  mono := fun _ _ h a =>
    or_mono (swtchSpec_mono h a) (or_mono (depositSpec_mono h a) (withdrawSpec_mono h a))

/-- The interface of the store at a family and a configuration. -/
theorem storeIface_eq (W : KCfg I U P → KProp I U) (a : KCfg I U P) :
    storeIface b D P Sw cs Pay W a =
      iprop(swtchSpec b P Sw cs Pay W a ∨ depositSpec b D P cs Pay W a ∨
        withdrawSpec b D P cs W a) :=
  rfl

/-- The weakest precondition of thread code: over the cut at `b`, with the store's interface, at
the empty hypothesis. -/
abbrev kwp (E : NSet (IName I)) (e : MExpr P) (Φ : Empty → KProp I U) : KProp I U :=
  pwp (cut b) (dec D) (storeIface b D P Sw cs Pay) ⊥ E e Φ

/-- The parked record of the context `c`: its save cell holds an address `a`, and its
continuation resumed at `a` is in `kwp`. -/
abbrev record (c : Nat) : KProp I U :=
  iprop(∃ a, Cell.mem c ↦ₘ a ∗ resume b P Pay (fun x => kwp b D P Sw cs Pay x.1 x.2.1 x.2.2) c a)

/-- The slot of the context `c` in the store: its record with `tokB c`, or `tokA c`. -/
abbrev slot (c : Nat) : KProp I U := iprop((record b D P Sw cs Pay c ∗ tokB c) ∨ tokA c)

/-- The body of the store: the slots of the contexts of `cs`. -/
def store : KProp I U := iprop([∗list] c ∈ cs, slot b D P Sw cs Pay c)

end defs

/-! ## Composability -/

section composable

variable {b : I} {D : (r : I) → U (Carrier KBase U r) → KProp I U} {P : Program}
  {Sw : Nat → Prop} {cs : List Nat} {Pay : Nat → Nat → KProp I U}

/-- The interface of the store is composable. It has no operation at a value, since the machine
has no values. An operation under an evaluation context, with a frame, is the operation itself
with the frame dropped: every evaluation context of the machine is the identity (`context_eq`)
and all postconditions are equal (`post_eq`). An operation at a mask is one at any larger mask:
the switch asks for a mask that contains `cut b` and resumes the caller at `cut b`, and the
deposit and the withdrawal take an ordinary step (`wpPre_mono_world`). -/
instance composable_storeIface : (storeIface b D P Sw cs Pay).Composable where
  not_value _ _ v _ := nomatch v
  ctx_frame ctx _ F W E e Ψ Φ := by
    rw [context_eq ctx e]
    obtain rfl : Ψ = post0 := post_eq Ψ
    obtain rfl : Φ = post0 := post_eq Φ
    exact sep_elim_left.trans ((storeIface b D P Sw cs Pay).mono (fun _ => or_intro_r) _)
  mask_mono W hW E E' e Φ hE := by
    have hw : wpPre (cut b) (dec D) W (E, e, Φ) ⊢ wpPre (cut b) (dec D) W (E', e, Φ) :=
      wpPre_mono_world (fun _ _ _ => .rfl) hE (fun _ _ => hW _ _ _ _ hE) (fun _ _ => .rfl)
    refine or_mono ?_ (or_mono ?_ ?_)
    · unfold swtchSpec
      exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
        exists_mono fun _ => sep_mono_left <| pure_mono fun ⟨h₁, h₂, h₃⟩ =>
          ⟨h₁, NSet.Subset.trans h₂ hE, h₃⟩
    · unfold depositSpec
      exact exists_mono fun _ => exists_mono fun _ => sep_mono_right <| sep_mono_right <|
        sep_mono_right <| sep_mono_right <| wand_mono_right hw
    · unfold withdrawSpec
      exact exists_mono fun _ => sep_mono_right <| sep_mono_right <| wand_mono_right <|
        wand_mono_right hw

/-- The specification of a kernel thread composes: `kwp` at the mask `E` holds over any domain
`S'` that contains the cut at `b`, at any mask `E'` that contains `E`, against the store's
interface (`gwp_mask_mono` and `pwp_mono_domain`). -/
theorem kwp_mono_world {S' E E' : NSet (IName I)} {e : MExpr P} {Φ : Empty → KProp I U}
    (hS : NSet.Subset (cut b) S') (hE : NSet.Subset E E') :
    kwp b D P Sw cs Pay E e Φ ⊢ pwp S' (dec D) (storeIface b D P Sw cs Pay) ⊥ E' e Φ :=
  (gwp_mask_mono hE).trans (pwp_mono_domain hS)

end composable

/-! ## Monotonicity and fitting -/

section props

variable {b : I} {D : (r : I) → U (Carrier KBase U r) → KProp I U} {P : Program}
  {Sw : Nat → Prop} {cs : List Nat} {Pay : Nat → Nat → KProp I U}

/-- The payloads fit at the rank `b` of the store. -/
class PayFits (b : I) (Pay : Nat → Nat → KProp I U) : Prop where
  /-- Every payload fits at `b`. -/
  fits : ∀ c h, Fits b (Pay c h)

/-- The configurations at which fitting at `b` is preserved: a mask below `b` and a postcondition
that fits at `b`. -/
abbrev Adm (b : I) (a : KCfg I U P) : Prop := NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)

/-- A payload is an atom of `fits_tac`: it fits by `PayFits`. -/
local macro_rules | `(tactic| fits_atom) => `(tactic| exact PayFits.fits _ _)

/-- The continuation of a context fits at `b` if the family does at the mask `cut b`. -/
theorem fits_resume [PayFits b Pay] {X : KCfg I U P → KProp I U}
    (hX : ∀ a, Adm b a → Fits b (X a)) (c a : Nat) : Fits b (resume b P Pay X c a) := by
  have hX' : ∀ h, Fits b (X (cut b, .run h, post0)) := fun h =>
    hX _ ⟨NSet.Subset.refl _, fun _ => fits_true b⟩
  fits_tac
  exact hX' _

/-- The interface of the store preserves fitting at `b`: the hypothesis `hJ` of
`fits_pwp_bot`. -/
theorem fits_storeIface [Stratified D] [PayFits b Pay] (X : KCfg I U P → KProp I U)
    (hX : ∀ a, Adm b a → Fits b (X a)) (a : KCfg I U P) (ha : Adm b a) :
    Fits b (storeIface b D P Sw cs Pay X a) := by
  have hw : Fits b (wpPre (cut b) (dec D) X a) :=
    fits_wpPre fits_wsat (NSet.Subset.refl _) (fun σ => fits_heapInterp b σ)
      (fun _ => fits_true b) X hX a ha
  refine Fits.or ?_ (Fits.or ?_ ?_)
  · unfold swtchSpec
    have hX' : ∀ h', Fits b (X (cut b, .run h', a.2.2)) := fun _ =>
      hX _ ⟨NSet.Subset.refl _, ha.2⟩
    fits_tac
    exact hX' _
  · unfold depositSpec
    exact Fits.exists fun _ => Fits.exists fun _ => (fits_pure _ _).sep <|
      (fits_pointsTo b _ _).sep <| (fits_pointsTo b _ _).sep <|
        (fits_resume hX _ _).sep ((fits_pointsTo b _ _).wand hw)
  · unfold withdrawSpec
    exact Fits.exists fun _ => (fits_pure _ _).sep <| (fits_pointsTo b _ _).sep <|
      (Fits.exists fun _ => fits_pointsTo b _ _).wand ((fits_pointsTo b _ _).wand hw)

/-- `kwp` at a mask below `b` fits at `b`: it can be stored at rank `b`. -/
theorem fits_kwp [Stratified D] [PayFits b Pay] {E : NSet (IName I)} {e : MExpr P}
    {Φ : Empty → KProp I U} (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (kwp b D P Sw cs Pay E e Φ) :=
  fits_pwp_bot (fun σ => fits_heapInterp b σ) (fun _ => fits_true b) fits_storeIface hE hΦ

/-- The record of a context fits at `b`. -/
theorem fits_record [Stratified D] [PayFits b Pay] (c : Nat) :
    Fits b (record b D P Sw cs Pay c) :=
  Fits.exists fun _ => (fits_pointsTo b _ _).sep
    (fits_resume (fun _ ha => fits_kwp ha.1 ha.2) _ _)

/-- The body of the store fits at `b`. -/
theorem fits_store [Stratified D] [PayFits b Pay] : Fits b (store b D P Sw cs Pay) :=
  Fits.bigSepL fun _ c => ((fits_record c).sep (fits_pointsTo b _ _)).or (fits_pointsTo b _ _)

/-- The store has the rank `b`, given by hand (instance search does not find the rank of `kwp`,
which comes from `fits_pwp_bot`). -/
instance hasRank_store [Stratified D] [PayFits b Pay] : HasRank (store b D P Sw cs Pay) b :=
  ⟨fits_store⟩

end props

/-! ## The store's accessor -/

section acc

variable {b : I} {D : (r : I) → U (Carrier KBase U r) → KProp I U} {P : Program}
  {Sw : Nat → Prop} {cs : List Nat} {Pay : Nat → Nat → KProp I U} {N : Name → Prop}

/-- Allocation of the store, from its slots, over a domain that contains its names. -/
theorem store_alloc [Stratified D] [PayFits b Pay] (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    {S E : NSet (IName I)} (hS : NSet.Subset (nspace b N) S) :
    iprop([∗list] c ∈ cs, slot b D P Sw cs Pay c) ⊢
      fupd S (dec D) E E (invP N (store b D P Sw cs Pay)) :=
  invP_alloc (D := D) (P := store b D P Sw cs Pay) hN hS

/-- The accessor of the store, with its body unfolded: opening it at a mask `E` that contains its
names yields the slots, and a way to close it with the slots. -/
theorem store_acc [Stratified D] [PayFits b Pay] {S E : NSet (IName I)}
    (hS : NSet.Subset (nspace b N) S) (hE : NSet.Subset (nspace b N) E) :
    invP N (store b D P Sw cs Pay) ⊢ fupd S (dec D) E (NSet.diff E (nspace b N))
      iprop(([∗list] c ∈ cs, slot b D P Sw cs Pay c) ∗
        (([∗list] c ∈ cs, slot b D P Sw cs Pay c) -∗
          fupd S (dec D) (NSet.diff E (nspace b N)) E emp)) :=
  invP_acc (D := D) (P := store b D P Sw cs Pay) hS hE

omit [Rank I] in
/-- Two distinct elements of a list, taken out of a big separating conjunction together, with
the way to put them back. -/
theorem bigSepL_mem_acc₂ {PROP : Type _} [BI PROP] {A : Type _} [DecidableEq A] {Φ : A → PROP}
    {l : List A}
    {x y : A} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    ([∗list] z ∈ l, Φ z) ⊢ Φ x ∗ Φ y ∗ (Φ x -∗ Φ y -∗ [∗list] z ∈ l, Φ z) := by
  have hp := List.perm_cons_erase hx
  have hy' : y ∈ l.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).2 hy
  refine (bigSepL_perm hp).1.trans ?_
  refine Entails.trans ?_ (sep_mono_right (sep_mono_right
    (wand_mono_right (wand_mono_right (bigSepL_perm hp).2))))
  iintro ⟨Hx, Hl⟩
  icases bigSepL_mem_acc hy' $$ Hl with ⟨Hy, Hback⟩
  isplitl [Hx]
  · iexact Hx
  isplitl [Hy]
  · iexact Hy
  iintro Hx Hy
  iapply bigSepL_cons.2
  isplitl [Hx]
  · iexact Hx
  · iapply Hback $$ Hy

/-- **The logical switch** on the slots of the store, from the context `old` to the context `new`
(both in `cs`): for `tokB old` and `tokA new`, the slots give `tokA old`, `tokB new` and the record
of `new`, and take the record of `old` back. The slot of `old` holds `tokA old`, since the caller
holds `tokB old`, and the slot of `new` holds the record of `new` with `tokB new`, since the caller
holds `tokA new`; so the two contexts differ. An implementation of the switch makes this exchange
while the store is open, around the step that reads the target's save cell (`swtch_linked`,
`routine_linked`). -/
theorem slots_exchange {old new : Nat} (hold : old ∈ cs) (hnew : new ∈ cs) :
    iprop(([∗list] c ∈ cs, slot b D P Sw cs Pay c) ∗ tokB old ∗ tokA new) ⊢
      iprop(tokA old ∗ tokB new ∗ record b D P Sw cs Pay new ∗
        (record b D P Sw cs Pay old -∗ [∗list] c ∈ cs, slot b D P Sw cs Pay c)) := by
  iintro ⟨Hst, HB, HA⟩
  by_cases hon : old = new
  · subst hon
    icases bigSepL_mem_acc hold $$ Hst with ⟨Hs, -⟩
    icases Hs with (⟨-, HB'⟩ | HA')
    · iexfalso
      iapply tokB_exclusive old
      isplitl [HB]
      · iexact HB
      · iexact HB'
    · iexfalso
      iapply tokA_exclusive old
      isplitl [HA]
      · iexact HA
      · iexact HA'
  icases bigSepL_mem_acc₂ hold hnew hon $$ Hst with ⟨Hso, Hsn, Hback⟩
  icases Hso with (⟨-, HB'⟩ | HAo)
  · iexfalso
    iapply tokB_exclusive old
    isplitl [HB]
    · iexact HB
    · iexact HB'
  icases Hsn with (⟨Hrec, HBn⟩ | HA')
  · iframe HAo HBn Hrec
    iintro Hrec
    iapply Hback $$ [Hrec HB] [HA]
    · ileft
      iframe Hrec HB
    · iright
      iexact HA
  · iexfalso
    iapply tokA_exclusive new
    isplitl [HA]
    · iexact HA
    · iexact HA'

end acc

/-! ## The operations implemented: linking -/

section linking

variable {b : I} {D : (r : I) → U (Carrier KBase U r) → KProp I U} {P : Program}
  {Sw : Nat → Prop} {cs : List Nat} {Pay : Nat → Nat → KProp I U} {N : Name → Prop}

variable (b D P Sw cs Pay N) in
/-- The linked family of the store: `linked` for the store's interface over `cut b`, the names
`nspace b N` and the store's handle. -/
abbrev storeLinked [Stratified D] [PayFits b Pay] : KCfg I U P → KProp I U :=
  linked (cut b) (dec D) (storeIface b D P Sw cs Pay) (nspace b N) (invP N (store b D P Sw cs Pay))

variable (b D P Sw cs Pay N) in
/-- An implementation of the switch at the switch points `Sw`: at every mask `E` that contains
the store's names, the store's handle and a switch whose caller's continuation is in `kwp` give a
weakest precondition over `cut b ∪ nspace b N` at the mask `E` into the linked family. It is the
part of the hypothesis `hlink` of `pwp_link` that depends on the code at the switch points; the
deposit and the withdrawal are implemented for every `Sw` (`deposit_linked`, `withdraw_linked`).
The `swtch` instruction is one implementation (`swtch_linked`, at `IsSwtch P`), a routine of three
instructions another (`routine_linked` in `Examples/Kernel/SwtchRoutine.lean`). -/
def SwtchLinked [Stratified D] [PayFits b Pay] : Prop :=
  ∀ {E : NSet (IName I)} {e : MExpr P} {Φ : Empty → KProp I U}, NSet.Subset (nspace b N) E →
    invP N (store b D P Sw cs Pay) ∗
      swtchSpec b P Sw cs Pay (fun a => kwp b D P Sw cs Pay a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅ (storeLinked b D P Sw cs Pay N) E e Φ

/-- The deposit is implemented: the store is opened, `tokA c` is swapped for the record of `c`
and `tokB c`, the store is closed, and the ordinary step that follows is linked
(`wpPre_linked`). -/
theorem deposit_linked [Stratified D] [PayFits b Pay] {E : NSet (IName I)} {e : MExpr P}
    {Φ : Empty → KProp I U} (hE : NSet.Subset (nspace b N) E) :
    invP N (store b D P Sw cs Pay) ∗
      depositSpec b D P cs Pay (fun a => kwp b D P Sw cs Pay a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅ (storeLinked b D P Sw cs Pay N) E e Φ := by
  unfold depositSpec
  iintro ⟨#HR, %c, %ad, %hc, Hm, HB, Hres, Hstep⟩
  have hTS : NSet.Subset (nspace b N) (NSet.union (cut b) (nspace b N)) :=
    fun _ hk => Or.inr hk
  iapply fupd_gwp
  imod store_acc hTS hE $$ HR with ⟨Hst, Hclose⟩
  icases bigSepL_mem_acc hc $$ Hst with ⟨Hs, Hback⟩
  icases Hs with (⟨-, HB'⟩ | HA)
  · iexfalso
    iapply tokB_exclusive c
    isplitl [HB]
    · iexact HB
    · iexact HB'
  imod Hclose $$ [Hback Hm Hres HB] with -
  · iapply Hback
    ileft
    isplitl [Hm Hres]
    · iexists ad
      isplitl [Hm]
      · iexact Hm
      · iexact Hres
    · iexact HB
  imodintro
  iapply wpPre_linked hE
  isplitr
  · iexact HR
  · iapply Hstep $$ HA

/-- The withdrawal is implemented: the store is opened, the record of `c` and `tokB c` are
swapped for `tokA c`, the store is closed, the continuation is dropped, and the ordinary step
that follows is linked (`wpPre_linked`). -/
theorem withdraw_linked [Stratified D] [PayFits b Pay] {E : NSet (IName I)} {e : MExpr P}
    {Φ : Empty → KProp I U} (hE : NSet.Subset (nspace b N) E) :
    invP N (store b D P Sw cs Pay) ∗
      withdrawSpec b D P cs (fun a => kwp b D P Sw cs Pay a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅ (storeLinked b D P Sw cs Pay N) E e Φ := by
  unfold withdrawSpec
  iintro ⟨#HR, %c, %hc, HA, Hstep⟩
  have hTS : NSet.Subset (nspace b N) (NSet.union (cut b) (nspace b N)) :=
    fun _ hk => Or.inr hk
  iapply fupd_gwp
  imod store_acc hTS hE $$ HR with ⟨Hst, Hclose⟩
  icases bigSepL_mem_acc hc $$ Hst with ⟨Hs, Hback⟩
  icases Hs with (⟨⟨%ad, Hm, -⟩, HB⟩ | HA')
  · imod Hclose $$ [Hback HA] with -
    · iapply Hback
      iright
      iexact HA
    imodintro
    iapply wpPre_linked hE
    isplitr
    · iexact HR
    · iapply Hstep $$ [Hm] HB
      iexists ad
      iexact Hm
  · iexfalso
    iapply tokA_exclusive c
    isplitl [HA]
    · iexact HA
    · iexact HA'

/-- The operations of the store's interface are implemented over `cut b ∪ nspace b N`, at every
mask that contains the store's names, given an implementation of the switch (`hsw`): the
hypothesis `hlink` of `pwp_link`. -/
theorem storeIface_linked [Stratified D] [PayFits b Pay] (hsw : SwtchLinked b D P Sw cs Pay N)
    {E : NSet (IName I)} {e : MExpr P} {Φ : Empty → KProp I U} (hE : NSet.Subset (nspace b N) E) :
    invP N (store b D P Sw cs Pay) ∗
      storeIface b D P Sw cs Pay (fun a => kwp b D P Sw cs Pay a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅ (storeLinked b D P Sw cs Pay N) E e Φ :=
  sep_or_left.1.trans (or_elim (hsw hE)
    (sep_or_left.1.trans (or_elim (deposit_linked hE) (withdraw_linked hE))))

/-- **Linking**, for every set of switch points `Sw` with an implementation of the switch
(`hsw`). The store's handle and the weakest precondition of thread code over `cut b` at the mask
`cut b` give a weakest precondition against the empty interface, at the empty hypothesis, over
`cut b ∪ nspace b N` at the mask `cut b ∪ nspace b N`, for every thread
(`pwp_link_mask_union`): `pwp_adequacy` applies to it. -/
theorem store_wp [Stratified D] [PayFits b Pay] (hsw : SwtchLinked b D P Sw cs Pay N)
    {e : MExpr P} {Φ : Empty → KProp I U} :
    invP N (store b D P Sw cs Pay) ∗ kwp b D P Sw cs Pay (cut b) e Φ ⊢
      pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅ ⊥ (NSet.union (cut b) (nspace b N)) e Φ :=
  pwp_link_mask_union fun _ _ _ hE => storeIface_linked hsw hE

end linking

/-! ## The switch as the `swtch` instruction -/

section instr

variable {b : I} {D : (r : I) → U (Carrier KBase U r) → KProp I U} {P : Program}
  {cs : List Nat} {Pay : Nat → Nat → KProp I U} {N : Name → Prop}

/-- The switch points of a program whose switch is the `swtch` instruction: the addresses of
`swtch`. -/
abbrev IsSwtch (P : Program) (a : Nat) : Prop := P.instr a = some .swtch

/-- **The switch is implemented by the `swtch` instruction**: the machine rule of `swtch` at the
pair `(linked ∨ pwp, pwp)`, with the store opened around the step, at a mask `E` that contains
`cut b` and the store's names. The target's record and `tokB new` are taken out with `tokA new`
before the step, and after it the caller's continuation, whose save cell now holds its return
address, is deposited as the record of `old` with `tokB old` in exchange for `tokA old`
(`slots_exchange`); the store is closed, the target's payload is built and its continuation, at
`cut b`, is resumed at the mask `E` (`gwp_mask_mono`), which lands in the linked family. -/
theorem swtch_linked [Stratified D] [PayFits b Pay] {E : NSet (IName I)} {e : MExpr P}
    {Φ : Empty → KProp I U} (hE : NSet.Subset (nspace b N) E) :
    invP N (store b D P (IsSwtch P) cs Pay) ∗
      swtchSpec b P (IsSwtch P) cs Pay
        (fun a => kwp b D P (IsSwtch P) cs Pay a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅
          (storeLinked b D P (IsSwtch P) cs Pay N) E e Φ := by
  unfold swtchSpec
  iintro ⟨#HR, %h, %asw, %old, %new, %aret, %hp, Hpc, Hie, Ha0, Ht0, Hra, ⟨%v, Hold⟩, HB, HA,
    Hpay, Hk⟩
  obtain ⟨he, hbE, hi, hold, hnew⟩ := hp
  obtain rfl : e = .run h := he
  obtain rfl : Φ = post0 := post_eq Φ
  have hTS : NSet.Subset (nspace b N) (NSet.union (cut b) (nspace b N)) :=
    fun _ hk => Or.inr hk
  iapply step_swtch_fupd_exists pwp_hstep (r := aret) (x := old) (y := new) (m₁ := v)
    (E' := NSet.diff E (nspace b N)) hi
  imod store_acc hTS hE $$ HR with ⟨Hst, Hclose⟩
  icases slots_exchange hold hnew $$ [Hst HB HA] with ⟨HAo, HBn, ⟨%m, Hmn, Hresn⟩, Hback⟩
  · iframe Hst HB HA
  imodintro
  iexists m
  iframe Hpc Hie Hra Ha0 Ht0 Hold Hmn
  iintro ⟨Hpc, Hie, Hra, Ha0, Ht0, Hold, Hmn⟩
  imod Hclose $$ [Hback Hold Hk] with -
  · iapply Hback
    iexists aret
    iframe Hold Hk
  imodintro
  ileft
  iapply linked_intro hE
  isplitr
  · iexact HR
  iapply gwp_mask_mono hbE
  iapply Hresn $$ %h Hpc Hra Hmn HBn [Hpay Hie Ha0 Ht0 HAo]
  iapply Hpay $$ Hie Ha0 Ht0 HAo

/-- **Linking** with the switch as the `swtch` instruction: `store_wp` at `IsSwtch P`, with the
implementation `swtch_linked`. -/
theorem store_wp_swtch [Stratified D] [PayFits b Pay] {e : MExpr P} {Φ : Empty → KProp I U} :
    invP N (store b D P (IsSwtch P) cs Pay) ∗ kwp b D P (IsSwtch P) cs Pay (cut b) e Φ ⊢
      pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅ ⊥ (NSet.union (cut b) (nspace b N)) e Φ :=
  store_wp swtch_linked

end instr

/-! ## The client rules -/

section client

variable {b : I} {D : (r : I) → U (Carrier KBase U r) → KProp I U} {P : Program}
  {Sw : Nat → Prop} {cs : List Nat} {Pay : Nat → Nat → KProp I U}

/-- The pair `(kwp, kwp)`: a step whose continuation is in `kwp` is in `kwp`. -/
theorem kwp_hstep (a : KCfg I U P) :
    wpPre (cut b) (dec D) (fun a => kwp b D P Sw cs Pay a.1 a.2.1 a.2.2) a ⊢
      kwp b D P Sw cs Pay a.1 a.2.1 a.2.2 :=
  wpPre_gwp_fold a

/-- The pair `(kwp, kwp)`: a switch whose continuation is in `kwp` is in `kwp`. -/
theorem kwp_hsw (a : KCfg I U P) :
    swtchSpec b P Sw cs Pay (fun a => kwp b D P Sw cs Pay a.1 a.2.1 a.2.2) a ⊢
      kwp b D P Sw cs Pay a.1 a.2.1 a.2.2 :=
  or_intro_l.trans (iface_gwp (J := storeIface b D P Sw cs Pay))

/-- The pair `(kwp, kwp)`: a deposit whose continuation is in `kwp` is in `kwp`. -/
theorem kwp_hdep (a : KCfg I U P) :
    depositSpec b D P cs Pay (fun a => kwp b D P Sw cs Pay a.1 a.2.1 a.2.2) a ⊢
      kwp b D P Sw cs Pay a.1 a.2.1 a.2.2 :=
  (or_intro_l.trans or_intro_r).trans (iface_gwp (J := storeIface b D P Sw cs Pay))

/-- The pair `(kwp, kwp)`: a withdrawal whose continuation is in `kwp` is in `kwp`. -/
theorem kwp_hwd (a : KCfg I U P) :
    withdrawSpec b D P cs (fun a => kwp b D P Sw cs Pay a.1 a.2.1 a.2.2) a ⊢
      kwp b D P Sw cs Pay a.1 a.2.1 a.2.2 :=
  (or_intro_r.trans or_intro_r).trans (iface_gwp (J := storeIface b D P Sw cs Pay))

variable {X : KCfg I U P → KProp I U}

/-- The pair `(X ∨ pwp X, pwp X)`: a switch whose continuation is in `X` or `pwp X` is in
`pwp X`. -/
theorem pwp_hsw (a : KCfg I U P) :
    swtchSpec b P Sw cs Pay
        (fun a => iprop(X a ∨ pwp (cut b) (dec D) (storeIface b D P Sw cs Pay) X a.1 a.2.1 a.2.2))
        a ⊢
      pwp (cut b) (dec D) (storeIface b D P Sw cs Pay) X a.1 a.2.1 a.2.2 :=
  or_intro_l.trans (iface_pwp (J := storeIface b D P Sw cs Pay))

/-- The pair `(X ∨ pwp X, pwp X)`: a deposit whose continuation is in `X` or `pwp X` is in
`pwp X`. -/
theorem pwp_hdep (a : KCfg I U P) :
    depositSpec b D P cs Pay
        (fun a => iprop(X a ∨ pwp (cut b) (dec D) (storeIface b D P Sw cs Pay) X a.1 a.2.1 a.2.2))
        a ⊢
      pwp (cut b) (dec D) (storeIface b D P Sw cs Pay) X a.1 a.2.1 a.2.2 :=
  (or_intro_l.trans or_intro_r).trans (iface_pwp (J := storeIface b D P Sw cs Pay))

/-- The pair `(X ∨ pwp X, pwp X)`: a withdrawal whose continuation is in `X` or `pwp X` is in
`pwp X`. -/
theorem pwp_hwd (a : KCfg I U P) :
    withdrawSpec b D P cs
        (fun a => iprop(X a ∨ pwp (cut b) (dec D) (storeIface b D P Sw cs Pay) X a.1 a.2.1 a.2.2))
        a ⊢
      pwp (cut b) (dec D) (storeIface b D P Sw cs Pay) X a.1 a.2.1 a.2.2 :=
  (or_intro_r.trans or_intro_r).trans (iface_pwp (J := storeIface b D P Sw cs Pay))

/-- The pair `(gwp g g, gwp r g)`, at any hypotheses: a switch whose continuation is in the weakest
precondition at the guarded hypothesis `g`, now usable at once, is in the weakest precondition at
`(r, g)` (`iface_gwp`). At `r = g = ⊥` it is `kwp_hsw`. -/
theorem gwp_hsw {r g : KCfg I U P → KProp I U} (a : KCfg I U P) :
    swtchSpec b P Sw cs Pay
        (fun a => gwp (cut b) (dec D) (storeIface b D P Sw cs Pay) g g a.1 a.2.1 a.2.2) a ⊢
      gwp (cut b) (dec D) (storeIface b D P Sw cs Pay) r g a.1 a.2.1 a.2.2 :=
  or_intro_l.trans (iface_gwp (J := storeIface b D P Sw cs Pay))

variable {V W : KCfg I U P → KProp I U} {h asw old new r : Nat} {Φ : Empty → KProp I U}

/-- The rule of the switch against the interface, for a pair `(V, W)` such that a switch whose
continuation is in `V` is in `W` (`hsw`): hart `h` at a switch point `asw` (`Sw asw`), interrupts
off, from the context `old` (in `a0`) to `new` (in `t0`), with the return address `r` in `ra`, its
save cell, `tokB old`, `tokA new`, the wand that builds the target's payload, and its own
continuation in `V`, resumed at `r` on any hart `h'`. -/
theorem step_swtch_iface (hsw : ∀ a, swtchSpec b P Sw cs Pay V a ⊢ W a) (hi : Sw asw)
    (hold : old ∈ cs) (hnew : new ∈ cs) :
    iprop(Cell.pc h ↦ₘ asw ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .a0 ↦ₘ old ∗ Cell.reg h .t0 ↦ₘ new ∗
      Cell.reg h .ra ↦ₘ r ∗ (∃ v, Cell.mem old ↦ₘ v) ∗ tokB old ∗ tokA new ∗
      (Cell.ie h ↦ₘ 0 -∗ Cell.reg h .a0 ↦ₘ old -∗ Cell.reg h .t0 ↦ₘ new -∗ tokA old -∗
        Pay new h) ∗
      ∀ h', Cell.pc h' ↦ₘ r -∗ Cell.reg h' .ra ↦ₘ r -∗ Cell.mem old ↦ₘ r -∗ tokB old -∗
        Pay old h' -∗ V (cut b, .run h', Φ)) ⊢ W (cut b, .run h, Φ) := by
  refine Entails.trans ?_ (hsw _)
  unfold swtchSpec
  iintro H
  iexists h, asw, old, new, r
  isplitr
  · ipureintro
    exact ⟨rfl, NSet.Subset.refl _, hi, hold, hnew⟩
  · iexact H

/-- The rule of the deposit against the interface, for a pair `(V, W)` such that a deposit whose
continuation is in `V` is in `W` (`hdep`): the continuation of a context `c` of `cs` in `V`,
resumed at `ad`, with its save cell holding `ad` and `tokB c`, is parked, and from `tokA c` the
configuration takes a step whose continuation is in `V`. -/
theorem step_deposit_iface (hdep : ∀ a, depositSpec b D P cs Pay V a ⊢ W a) {c ad : Nat}
    (hc : c ∈ cs) {a : KCfg I U P} :
    iprop(Cell.mem c ↦ₘ ad ∗ tokB c ∗ resume b P Pay V c ad ∗
      (tokA c -∗ wpPre (cut b) (dec D) V a)) ⊢ W a := by
  refine Entails.trans ?_ (hdep _)
  unfold depositSpec
  iintro H
  iexists c, ad
  isplitr
  · ipureintro
    exact hc
  · iexact H

/-- The rule of the withdrawal against the interface, for a pair `(V, W)` such that a withdrawal
whose continuation is in `V` is in `W` (`hwd`): for `tokA c` of a context `c` of `cs`, from the
save cell of `c` and `tokB c` the configuration takes a step whose continuation is in `V`. -/
theorem step_withdraw_iface (hwd : ∀ a, withdrawSpec b D P cs V a ⊢ W a) {c : Nat}
    (hc : c ∈ cs) {a : KCfg I U P} :
    iprop(tokA c ∗ ((∃ v, Cell.mem c ↦ₘ v) -∗ tokB c -∗ wpPre (cut b) (dec D) V a)) ⊢ W a := by
  refine Entails.trans ?_ (hwd _)
  unfold withdrawSpec
  iintro H
  iexists c
  isplitr
  · ipureintro
    exact hc
  · iexact H

end client

end NoStepIndex.Kernel

end

import CallStudy.ParkCalls

/-! # Parked proofs: persistent tokens

A persistent entry is a persistent proof that is parked at a physical step for a persistent token.
The token may be used any number of times, by several threads at once. What makes this sound is a
condition on the *entry*: its proof begins with a layer of `calls`, that is with a physical step or
with an operation of the exclusive tokens (`pentry`). The handoff needs no condition. It is a third
operation of the call specification, usable at once, and counts as progress like any other call
(`pcalls`, `pcalls_adequacy`).

A handoff to a persistent entry ends in the first layer of the entry, so a chain of handoffs is
bounded as before by the number of exclusive entries that are not spent. Were an entry an arbitrary
proof, it could be proved by a handoff to itself, and a program that gets stuck after one step would
have a proof (`loose_stuck`, `ParkPersistHeap.lean`), whether the handoff is allowed at once or only
after a step.

The adequacy proof keeps the pool of parked proofs in the state interpretation. The pool mentions
the judgment that is being run, which is defined with the original state interpretation, so nothing
is circular; the judgment is then included in the package's weakest precondition of a closed
program at the larger state interpretation (`run_le_pwp`), and its adequacy lemmas apply.

## Main statements
`pentry`, `pcalls`, `gwp_phandoff`, `gwp_deposit_pure`, `gwp_deposit_after`, `run_le_pwp`,
`pcalls_adequacy`, `loose_stuck`, `loose_stuck_guarded`, `parkNow_stuck` -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkPersist
open Iris BI BigSepL BigSepL2 Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals (Ordinal)
open Park ParkCalls

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]

/-- Ghost state for a table of persistent entries, over the type `K` of contracts alone. -/
structure PTokens (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)] (K : Type) where
  /-- The table, held by the adequacy proof. -/
  auth : List K → iProp B GF
  /-- The `n`-th entry has the contract `φ`. -/
  tok : Nat → K → iProp B GF
  /-- A token is persistent. -/
  persistent : ∀ n φ, Persistent (tok n φ)
  /-- Append a contract. -/
  alloc : ∀ T φ, auth T ⊢ |==> (auth (T ++ [φ]) ∗ tok T.length φ)
  /-- A token agrees with the table. -/
  lookup : ∀ T n φ, auth T ∗ tok n φ ⊢ ⌜T[n]? = some φ⌝

/-- No exclusive tokens, for a program that parks only persistent entries. -/
def noTokens : Tokens B GF Empty where
  auth _ := iprop(emp)
  tok _ φ := nomatch φ
  alloc _ φ := nomatch φ
  lookup _ _ φ := nomatch φ
  excl _ φ := nomatch φ

theorem noTokens_auth : ⊢ (noTokens : Tokens B GF Empty).auth [] := .rfl

instance {K : Type} (pk : PTokens B GF K) (n : Nat) (φ : K) : Persistent (pk.tok n φ) :=
  pk.persistent n φ

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
variable {K K' : Type}

/-! ## A call specification from a family of configurations -/

/-- The operation `S`, which gives a proof of a configuration `(E₀, e, Ψ)` that the caller chooses,
as a call specification. It is the form of `calls`. -/
abbrev ofConf (S : (Conf B GF Expr Val → iProp B GF) → Conf B GF Expr Val → iProp B GF)
    (hS : ∀ ⦃W W'⦄, (∀ a, W a ⊢ W' a) → ∀ x, S W x ⊢ S W' x) : CallSpec B GF Expr Val where
  spec W E e Q := iprop(⌜toVal e = none⌝ ∗ ∃ (E₀ : NSet Name) (Ψ : Val → iProp B GF), ⌜E₀ ⊆ E⌝ ∗
    (∀ v, Ψ v -∗ Q v) ∗ S W (E₀, e, Ψ))
  mono _ _ hW _ _ _ := sep_mono_right <| exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right <| sep_mono_right <| hS hW _
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, %E₀, %Ψ, %hE, HΨ, H⟩, HQ⟩
    iframe %he
    iexists E₀, Ψ
    iframe %hE H
    iintro %v Hv
    iapply HQ
    iapply HΨ $$ Hv
  not_value _ _ _ _ := sep_elim_left
  mask_mono _ _ _ _ _ hE := sep_mono_right <| exists_mono fun _ => exists_mono fun _ =>
    sep_mono_left <| pure_mono fun h => subset_trans h hE

variable [ProgramG B GF State Val]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {tk : Tokens B GF K} {interp : K → Conf B GF Expr Val → iProp B GF}
  {pk : PTokens B GF K'} {pinterp : K' → Conf B GF Expr Val → iProp B GF}
  {N : (Conf B GF Expr Val → iProp B GF) → K' → iProp B GF}
  {W W' : Conf B GF Expr Val → iProp B GF} {E E₀ E₁ E₂ : NSet Name} {e : Expr}
  {Φ Ψ : Val → iProp B GF} {J : CallSpec B GF Expr Val} {r g : Conf B GF Expr Val → iProp B GF}

theorem gwp_ofConf {S : (Conf B GF Expr Val → iProp B GF) → Conf B GF Expr Val → iProp B GF}
    {hS : ∀ ⦃W W'⦄, (∀ a, W a ⊢ W' a) → ∀ x, S W x ⊢ S W' x} (hJ : ofConf S hS ≤ J)
    (ctx : Expr → Expr) [Context ctx] (he : toVal e = none) (hE : E₀ ⊆ E) :
    S (gwpConf β d J g g) (E₀, e, Ψ) ∗ (∀ v, Ψ v -∗ gwp β d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ := by
  refine Entails.trans ?_ (gwp_bind_guarded (Ψ := Ψ) ctx he)
  iintro ⟨H, HK⟩
  iframe HK
  iapply CallSpec.gwp_call_le hJ
  change _ ⊢ iprop(⌜toVal e = none⌝ ∗ ∃ (E₀ : NSet Name) (Ψ' : Val → iProp B GF), ⌜E₀ ⊆ E⌝ ∗
    (∀ v, Ψ' v -∗ Ψ v) ∗ S (gwpConf β d J g g) (E₀, e, Ψ'))
  iintro H
  iframe %he
  iexists E₀, Ψ
  iframe %hE H
  iintro %v Hv
  iexact Hv

/-! ## Persistent entries and the operations -/

/-- A persistent entry: a persistent proof, from the condition of the contract, of one layer against
`calls` that continues in `W`. The layer is a physical step or an operation of the exclusive tokens;
it is not a handoff to a persistent entry. -/
abbrev pentry (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (pinterp : K' → Conf B GF Expr Val → iProp B GF) (W : Conf B GF Expr Val → iProp B GF)
    (φ : K') : iProp B GF :=
  iprop(□ ∀ x, pinterp φ x -∗ wpStep β d (calls β d tk interp) W x)

omit [InvIn GF U] [ProgramG B GF State Val] in
/-- Use a persistent entry at `x`: its token and its contract's condition. -/
abbrev phandoff (pk : PTokens B GF K') (pinterp : K' → Conf B GF Expr Val → iProp B GF)
    (x : Conf B GF Expr Val) : iProp B GF :=
  iprop(∃ n φ, pk.tok n φ ∗ pinterp φ x)

/-- A step of the program after which an entry is deposited for a persistent token. What an entry
is, is given by `N`, so that the limit can be stated for another kind of entry. The token is there
before the entry is proved, so an entry may mention its own token, for instance through an
invariant that is allocated at this step. -/
def stepDeposit (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (pk : PTokens B GF K') (N : (Conf B GF Expr Val → iProp B GF) → K' → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) : Conf B GF Expr Val → iProp B GF
  | (E, e, Φ) => iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ ∅ iprop(∃ φ : K', ∀ n, pk.tok n φ -∗
          fupd β d ∅ E iprop(N W φ ∗ stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
            [∗list] ef ∈ efs, W (⊤, ef, forkPost)))))

theorem stepDeposit_eq :
    stepDeposit β d pk N W (E, e, Φ) = iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ ∅ iprop(∃ φ : K', ∀ n, pk.tok n φ -∗
          fupd β d ∅ E iprop(N W φ ∗ stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
            [∗list] ef ∈ efs, W (⊤, ef, forkPost))))) :=
  rfl

theorem stepDeposit_mono (hN : ∀ ⦃W W'⦄, (∀ a, W a ⊢ W' a) → ∀ φ, N W φ ⊢ N W' φ)
    ⦃W W' : Conf B GF Expr Val → iProp B GF⦄ (hW : ∀ a, W a ⊢ W' a) (x : Conf B GF Expr Val) :
    stepDeposit β d pk N W x ⊢ stepDeposit β d pk N W' x := by
  obtain ⟨E, e, Φ⟩ := x
  exact forall_mono fun σ => wand_mono_right <| fupd_mono <| sep_mono_right <|
    forall_mono fun obs => forall_mono fun e₂ => forall_mono fun σ₂ => forall_mono fun efs =>
      wand_mono_right <| fupd_mono <| exists_mono fun φ => forall_mono fun n => wand_mono_right <|
        fupd_mono <| sep_mono (hN hW φ) <| sep_mono_right <|
          sep_mono (hW _) <| bigSepL_mono fun _ => hW _

theorem pentry_mono ⦃W W' : Conf B GF Expr Val → iProp B GF⦄ (hW : ∀ a, W a ⊢ W' a) (φ : K') :
    pentry β d tk interp pinterp W φ ⊢ pentry β d tk interp pinterp W' φ :=
  intuitionistically_mono <| forall_mono fun x => wand_mono_right <| wpStep_monotone hW x

/-- Deposits of entries of the kind `N`, as calls. -/
abbrev deposits (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (pk : PTokens B GF K') (N : (Conf B GF Expr Val → iProp B GF) → K' → iProp B GF)
    (hN : ∀ ⦃W W'⦄, (∀ a, W a ⊢ W' a) → ∀ φ, N W φ ⊢ N W' φ) : CallSpec B GF Expr Val :=
  ofConf (stepDeposit β d pk N) (stepDeposit_mono hN)

omit [InvIn GF U] [ProgramG B GF State Val] in
/-- Handoffs to persistent entries, as calls. -/
abbrev phandoffs (pk : PTokens B GF K') (pinterp : K' → Conf B GF Expr Val → iProp B GF) :
    CallSpec B GF Expr Val :=
  ofConf (fun _ => phandoff pk pinterp) fun _ _ _ _ => .rfl

/-- The operations of parked proofs with both kinds of tokens. -/
def pcalls (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (pk : PTokens B GF K') (pinterp : K' → Conf B GF Expr Val → iProp B GF) :
    CallSpec B GF Expr Val :=
  calls β d tk interp ∪
    (deposits β d pk (pentry β d tk interp pinterp) pentry_mono ∪ phandoffs pk pinterp)

theorem calls_le_pcalls :
    calls β d tk interp ≤ (pcalls β d tk interp pk pinterp : CallSpec B GF Expr Val) :=
  CallSpec.le_union_left

theorem deposits_le_pcalls : deposits β d pk (pentry β d tk interp pinterp) pentry_mono ≤
    (pcalls β d tk interp pk pinterp : CallSpec B GF Expr Val) :=
  CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_right

theorem phandoffs_le_pcalls :
    phandoffs pk pinterp ≤ (pcalls β d tk interp pk pinterp : CallSpec B GF Expr Val) :=
  CallSpec.le_trans CallSpec.le_union_right CallSpec.le_union_right

/-! ## The rules -/

/-- Hand off a subexpression to a persistent entry, at once. The token is not consumed. -/
theorem gwp_phandoff (hJ : phandoffs pk pinterp ≤ J) (ctx : Expr → Expr) [Context ctx] {n : Nat}
    {φ : K'} (he : toVal e = none) (hE : E₀ ⊆ E) :
    pk.tok n φ ∗ pinterp φ (E₀, e, Ψ) ∗ (∀ v, Ψ v -∗ gwp β d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ := by
  refine Entails.trans ?_ (gwp_ofConf (Ψ := Ψ) hJ ctx he hE)
  iintro ⟨Ht, Hi, HK⟩
  iframe HK
  iexists n, φ
  iframe Ht Hi

/-- `gwp_phandoff` with no context. -/
theorem ptok_entry (hJ : phandoffs pk pinterp ≤ J) {n : Nat} {φ : K'} (he : toVal e = none) :
    pk.tok n φ ⊢ pinterp φ (E, e, Φ) -∗ gwp β d J r g E e Φ := by
  iintro Ht Hi
  iapply gwp_phandoff hJ (fun e => e) he subset_refl (Ψ := Φ)
  iframe Ht Hi
  iintro %v Hv
  iapply gwp_value $$ Hv

variable {hN : ∀ ⦃W W'⦄, (∀ a, W a ⊢ W' a) → ∀ φ, N W φ ⊢ N W' φ}

/-- Deposit an entry at a pure step. The entry is proved with its own token at hand. -/
theorem gwp_deposit_pure [Inhabited State] (hJ : deposits β d pk N hN ≤ J) (φ : K') {e' : Expr}
    (hstep : e -ᵖ-> e') :
    (∀ n, pk.tok n φ -∗ fupd β d E E iprop(N (gwpConf β d J g g) φ ∗ gwp β d J g g E e' Φ)) ⊢
      gwp β d J r g E e Φ := by
  have he : toVal e = none :=
    toVal_none_of_reducible (reducible_of_reducibleNoObs (hstep.safe default))
  refine Entails.trans ?_ (gwp_ofConf (Ψ := Φ) hJ (fun e => e) he subset_refl)
  iintro H
  isplitl
  · rw [stepDeposit_eq]
    iintro %σ HSI
    imod fupd_mask_subset (β := β) (d := d) empty_subset with Hclose
    imodintro
    isplitr
    · ipureintro; exact reducible_of_reducibleNoObs (hstep.safe σ)
    iintro %obs %e₂ %σ₂ %efs %hs
    obtain ⟨-, rfl, rfl, rfl⟩ := hstep.deterministic hs
    imodintro
    iexists φ
    iintro %n Ht
    imod Hclose
    imod H $$ Ht with ⟨HN, H⟩
    imodintro
    iframe HN HSI H
    iapply bigSepL_nil.2
    iempintro
  · iintro %v Hv
    iapply gwp_value $$ Hv

/-- Deposit an entry that is chosen after an atomic step, inside an opened invariant. -/
theorem gwp_deposit_after (hJ : deposits β d pk N hN ≤ J) (he : toVal e = none)
    [Atomic (State := State) .WeaklyAtomic e] :
    fupd β d E₁ E₂ (pwp β d ∅ ⊥ E₂ e (fun v => iprop(∃ φ, ∀ n, pk.tok n φ -∗
        fupd β d E₂ E₁ iprop(N (gwpConf β d J g g) φ ∗ Φ v)))) ⊢
      gwp β d J r g E₁ e Φ := by
  refine Entails.trans ?_ (gwp_ofConf (Ψ := Φ) hJ (fun e => e) he subset_refl)
  iintro H
  isplitl
  · rw [stepDeposit_eq]
    iintro %σ HSI
    imod H with H
    icases (wpPre_fp_of_toVal_none (W := pwpConf β d ∅ ⊥) pwp_empty_fp he).1 $$ H with H
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, H, Hefs⟩
    cases h₂ : toVal e₂ with
    | some v₂ =>
      obtain rfl := coe_of_toVal_eq_some h₂
      imod pwp_value_inv $$ H with ⟨%φ, H⟩
      imod fupd_mask_subset (β := β) (d := d) empty_subset with Hback
      imodintro
      iexists φ
      iintro %n Ht
      imod Hback
      imod H $$ Ht with ⟨HN, H⟩
      imodintro
      iframe HN HSI
      isplitl [H]
      · iapply gwp_value $$ H
      · iapply bigSepL_mono (fun _ => gwp_of_pwp_bot.trans gwp_of_empty) $$ Hefs
    | none =>
      have hirr : Irreducible (e₂, σ₂) := Atomic.atomic (a := .WeaklyAtomic) hstep
      icases (wpPre_fp_of_toVal_none (W := pwpConf β d ∅ ⊥) pwp_empty_fp h₂).1 $$ H with H
      imod H $$ HSI with ⟨%hred₂, -⟩
      exact absurd hred₂ (not_reducible_iff_irreducible.2 hirr)
  · iintro %v Hv
    iapply gwp_value $$ Hv

/-! ## Adequacy -/

section adequacy

/-- The weakest precondition that the adequacy proof runs. -/
abbrev run (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (pk : PTokens B GF K') (pinterp : K' → Conf B GF Expr Val → iProp B GF) :
    Conf B GF Expr Val → iProp B GF :=
  pwpConf β d (pcalls β d tk interp pk pinterp) ⊥

/-- The pool: the exclusive entries, at most `k` of them not spent, and the persistent ones. -/
def pool (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (pk : PTokens B GF K') (pinterp : K' → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) (k : Nat) : iProp B GF :=
  iprop(∃ T S, ⌜unspent T ≤ k⌝ ∗ table tk interp W T ∗ pk.auth S ∗
    [∗list] φ ∈ S, pentry β d tk interp pinterp W φ)

/-- The program parameters whose state interpretation holds the pool. Not an instance. -/
abbrev poolG (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (pk : PTokens B GF K') (pinterp : K' → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) : ProgramG B GF State Val where
  stateInterp σ := iprop(stateInterp σ ∗ ∃ k, pool β d tk interp pk pinterp W k)
  forkPost := forkPost

/-- A step from a state and a pool that are given, to a state with a pool: `wpPre` at `poolG`, but
for the pool in its premise. -/
def ran (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (pk : PTokens B GF K') (pinterp : K' → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) : Conf B GF Expr Val → iProp B GF
  | (E, e, Φ) => iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ E iprop((stateInterp σ₂ ∗ ∃ k, pool β d tk interp pk pinterp W k) ∗
          W (E, e₂, Φ) ∗ [∗list] ef ∈ efs, W (⊤, ef, forkPost))))

theorem ran_eq :
    ran β d tk interp pk pinterp W (E, e, Φ) = iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ E iprop((stateInterp σ₂ ∗ ∃ k, pool β d tk interp pk pinterp W k) ∗
          W (E, e₂, Φ) ∗ [∗list] ef ∈ efs, W (⊤, ef, forkPost)))) :=
  rfl

theorem fupd_ran : fupd β d E E (ran β d tk interp pk pinterp W (E, e, Φ)) ⊢
    ran β d tk interp pk pinterp W (E, e, Φ) := by
  rw [ran_eq]
  iintro H %σ HSI
  imod H
  iapply H $$ HSI

theorem ran_bind (ctx : Expr → Expr) [Context ctx] {R : iProp B GF} (he : toVal e = none)
    (hE : E₀ ⊆ E) (hW : ∀ e₂, W (E₀, e₂, Ψ) ∗ R ⊢ W (E, ctx e₂, Φ)) :
    ran β d tk interp pk pinterp W (E₀, e, Ψ) ∗ R ⊢
      ran β d tk interp pk pinterp W (E, ctx e, Φ) := by
  rw [ran_eq, ran_eq]
  iintro ⟨H, HR⟩ %σ HSI
  imod fupd_mask_subset (β := β) (d := d) hE with Hclose
  imod H $$ HSI with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact Context.reducible_fill ctx hred
  iintro %obs %e₂' %σ₂ %efs %hstep
  obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv he hstep
  imod H $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, H, Hefs⟩
  imod Hclose
  imodintro
  iframe HSI Hefs
  iapply hW
  iframe H HR

/-- A step that parks exclusive entries puts them into the pool. -/
theorem stepPark_ran {k : Nat} :
    pool β d tk interp pk pinterp W k ∗ stepPark β d tk interp W (E, e, Φ) ⊢
      ran β d tk interp pk pinterp W (E, e, Φ) := by
  rw [stepPark_eq, ran_eq]
  unfold pool
  iintro ⟨⟨%T, %S, -, HT, HS⟩, H⟩ %σ HSI
  imod H $$ HSI with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact hred
  iintro %obs %e₂ %σ₂ %efs %hstep
  imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨%φs, Hs, H⟩
  imod park $$ [$HT $Hs] with ⟨%ns, HT, Hts⟩
  imod H $$ %ns Hts with ⟨HSI, H, Hefs⟩
  imodintro
  iframe HSI H Hefs
  iexists unspent (T ++ φs.map (·, false)), T ++ φs.map (·, false), S
  iframe HT HS
  ipureintro
  exact Nat.le_refl _

/-- A deposit puts its entry into the pool. -/
theorem stepDeposit_ran {k : Nat} :
    pool β d tk interp pk pinterp W k ∗
        stepDeposit β d pk (pentry β d tk interp pinterp) W (E, e, Φ) ⊢
      ran β d tk interp pk pinterp W (E, e, Φ) := by
  rw [stepDeposit_eq, ran_eq]
  unfold pool
  iintro ⟨⟨%T, %S, %hk, HT, Ha, #HS⟩, H⟩ %σ HSI
  imod H $$ HSI with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact hred
  iintro %obs %e₂ %σ₂ %efs %hstep
  imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨%φ, H⟩
  imod pk.alloc S φ $$ Ha with ⟨Ha, Ht⟩
  imod H $$ Ht with ⟨#HN, HSI, H, Hefs⟩
  imodintro
  iframe HSI H Hefs
  iexists k, T, S ++ [φ]
  iframe %hk HT Ha
  iapply bigSepL_snoc.2
  iframe HS HN

/-- A handoff to an exclusive entry spends it. -/
theorem pool_handoff {k : Nat} (x : Conf B GF Expr Val) :
    pool β d tk interp pk pinterp W k ∗ handoff tk interp x ⊢
      ∃ k', ⌜k' < k⌝ ∗ pool β d tk interp pk pinterp W k' ∗ W x := by
  unfold pool
  iintro ⟨⟨%T, %S, %hk, HT, HS⟩, H⟩
  icases table_handoff x $$ [$HT $H] with ⟨%T', %hlt, HT, H⟩
  iexists unspent T'
  iframe H
  isplitr
  · ipureintro
    exact Nat.lt_of_lt_of_le hlt hk
  iexists T', S
  iframe HT HS
  ipureintro
  exact Nat.le_refl _

/-- A handoff to a persistent entry gives the first layer of its proof. The pool is unchanged. -/
theorem pool_phandoff {k : Nat} (x : Conf B GF Expr Val) :
    pool β d tk interp pk pinterp W k ∗ phandoff pk pinterp x ⊢
      pool β d tk interp pk pinterp W k ∗ wpStep β d (calls β d tk interp) W x := by
  unfold pool
  iintro ⟨⟨%T, %S, %hk, HT, Ha, #HS⟩, %n, %φ, Ht, Hi⟩
  icases pk.lookup S n φ $$ [$Ha $Ht] with %hn
  ihave #He := bigSepL_lookup hn $$ HS
  isplitl [HT Ha]
  · iexists T, S
    iframe %hk HT Ha HS
  · iapply He $$ Hi

/-- Bind in the judgment that is run, at a smaller mask. -/
theorem run_bind (ctx : Expr → Expr) [Context ctx] (hE : E₀ ⊆ E) (e₂ : Expr) :
    run β d tk interp pk pinterp (E₀, e₂, Ψ) ∗
        (∀ v, Ψ v -∗ run β d tk interp pk pinterp (E, ctx (ofVal v), Φ)) ⊢
      run β d tk interp pk pinterp (E, ctx e₂, Φ) :=
  (sep_mono_left (gwp_mask_mono hE)).trans (gwp_bind_wand ctx)

/-- One layer against `calls` steps, if the judgment does with fewer exclusive entries. -/
theorem calls_ran (k : Nat) (e : Expr) (he : toVal e = none)
    (ih : ∀ k' < k, ∀ e : Expr, toVal e = none → ∀ E Φ,
      pool β d tk interp pk pinterp (run β d tk interp pk pinterp) k' ∗
        run β d tk interp pk pinterp (E, e, Φ) ⊢
          ran β d tk interp pk pinterp (run β d tk interp pk pinterp) (E, e, Φ)) :
    pool β d tk interp pk pinterp (run β d tk interp pk pinterp) k ∗
        wpStep β d (calls β d tk interp) (run β d tk interp pk pinterp) (E, e, Φ) ⊢
      ran β d tk interp pk pinterp (run β d tk interp pk pinterp) (E, e, Φ) := by
  iintro ⟨HP, H⟩
  iapply fupd_ran
  icases wpStep_elim $$ H with H
  imod H with (H | H)
  · imodintro
    iapply stepPark_ran
    iframe HP
    iapply wpPre_stepPark he $$ H
  rw [CallSpec.call_eq]
  icases H with ⟨%ctx, %e', %hctx, H⟩
  obtain ⟨hctx, rfl⟩ := hctx
  rw [calls_spec]
  icases H with ⟨%he', %E₀, %Ψ, %hE, HK, (H | H)⟩
  · icases pool_handoff _ $$ [$HP $H] with ⟨%k', %hlt, HP, H⟩
    imodintro
    iapply ih k' hlt _ he
    iframe HP
    iapply run_bind ctx hE
    iframe H HK
  · imodintro
    iapply ran_bind ctx he' hE (run_bind ctx hE)
    iframe HK
    iapply stepPark_ran
    iframe HP H

/-- The judgment that is run takes a step from any pool. -/
theorem run_ran (k : Nat) : ∀ e : Expr, toVal e = none → ∀ E Φ,
    pool β d tk interp pk pinterp (run β d tk interp pk pinterp) k ∗
      run β d tk interp pk pinterp (E, e, Φ) ⊢
        ran β d tk interp pk pinterp (run β d tk interp pk pinterp) (E, e, Φ) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro e he E Φ
  iintro ⟨HP, H⟩
  iapply fupd_ran
  icases pwp_unfold.1 $$ H with H
  icases wpStep_elim $$ H with H
  imod H with (H | H)
  · imodintro
    iapply stepPark_ran
    iframe HP
    iapply wpPre_stepPark he $$ H
  icases (show (pcalls β d tk interp pk pinterp).call _ _ ⊢ _ from
    (CallSpec.call_union _).1) $$ H with (H | H)
  · imodintro
    iapply calls_ran k e he ih
    iframe HP
    iapply call_wpStep $$ H
  icases (CallSpec.call_union _).1 $$ H with (H | H)
  all_goals
    rw [CallSpec.call_eq]
    icases H with ⟨%ctx, %e', %hctx, %he', %E₀, %Ψ, %hE, HK, H⟩
    obtain ⟨hctx, rfl⟩ := hctx
    imodintro
    iapply ran_bind ctx he' hE (run_bind ctx hE)
    iframe HK
  · iapply stepDeposit_ran
    iframe HP H
  · icases pool_phandoff _ $$ [$HP $H] with ⟨HP, H⟩
    iapply calls_ran k e' he' ih
    iframe HP H

/-- The judgment is included in the weakest precondition of the package for a closed program, at the
state interpretation that holds the pool. -/
theorem run_le_pwp (x : Conf B GF Expr Val) :
    run β d tk interp pk pinterp x ⊢
      @pwpConf B _ GF _ U _ Expr State Obs Val _
        (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d ∅ ⊥ x := by
  rw [congrFun (@pwp_eq_gfp B _ GF _ U _ Expr State Obs Val _ (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d ∅) x]
  refine Lattice.pi_le_iff_entails.1 (Lattice.gfp_coind
    (F := @wpStep B _ GF _ U _ Expr State Obs Val _ (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d ∅)
    (x := run β d tk interp pk pinterp) (Lattice.pi_le_iff_entails.2 fun x => ?_)) x
  obtain ⟨E, e, Φ⟩ := x
  refine Entails.trans ?_ (@wpPre_wpStep B _ GF _ U _ Expr State Obs Val _ (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d ∅ _ E e Φ)
  cases he : toVal e with
  | some v =>
    obtain rfl := coe_of_toVal_eq_some he
    rw [@wpPre_of_toVal_some B _ GF _ U _ Expr State Obs Val _ (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d _ E _ v Φ he]
    exact pwp_value_inv
  | none =>
    rw [@wpPre_of_toVal_none B _ GF _ U _ Expr State Obs Val _ (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d _ E _ Φ he]
    have hs (σ : State) :
        (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)).stateInterp σ ⊢
          stateInterp σ ∗ ∃ k, pool β d tk interp pk pinterp (run β d tk interp pk pinterp) k :=
      .rfl
    iintro H %σ HP
    icases hs σ $$ HP with ⟨HSI, %k, HP⟩
    icases run_ran k e he E Φ $$ [$HP $H] with H
    rw [ran_eq]
    iapply H $$ HSI

/-- **Adequacy** with both kinds of tokens. -/
theorem pcalls_adequacy {P : iProp B GF} (hP : Initial β P) {e : Expr} {σ : State}
    {φ : Val → Prop}
    (h : P ⊢ |==> ∃ (d : Label Ordinal.{0} B GF U → iProp B GF) (tk : Tokens B GF K)
      (interp : K → Conf B GF Expr Val → iProp B GF) (pk : PTokens B GF K')
      (pinterp : K' → Conf B GF Expr Val → iProp B GF), fupd β d ⊤ ⊤
        iprop(stateInterp σ ∗ tk.auth [] ∗ pk.auth [] ∗
          pwp β d (pcalls β d tk interp pk pinterp) ⊥ ⊤ e (fun v => iprop(⌜φ v⌝)))) :
    Adequate e σ φ := by
  -- The start of the package's adequacy proof, at the state interpretation with the pool.
  have start (d : Label Ordinal.{0} B GF U → iProp B GF) (tk : Tokens B GF K)
      (interp : K → Conf B GF Expr Val → iProp B GF) (pk : PTokens B GF K')
      (pinterp : K' → Conf B GF Expr Val → iProp B GF) :
      iprop(stateInterp σ ∗ tk.auth [] ∗ pk.auth [] ∗
        pwp β d (pcalls β d tk interp pk pinterp) ⊥ ⊤ e (fun v => iprop(⌜φ v⌝))) ⊢
      iprop((poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)).stateInterp σ ∗
        @wptp B _ GF _ U _ Expr State Obs Val _
          (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d [e]
          [fun v => iprop(⌜φ v⌝)]) := by
    have hpool : iprop(stateInterp σ ∗ tk.auth [] ∗ pk.auth []) ⊢
        (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)).stateInterp σ := by
      change _ ⊢ iprop(stateInterp σ ∗
        ∃ k, pool β d tk interp pk pinterp (run β d tk interp pk pinterp) k)
      iintro ⟨HSI, Ha, Hp⟩
      iframe HSI
      iexists 0
      unfold pool
      iexists [], []
      isplitr
      · ipureintro
        exact Nat.le_refl _
      isplitl [Ha]
      · isplitl [Ha]
        · rw [List.map_nil]
          iexact Ha
        iapply bigSepL_nil.2
        iempintro
      iframe Hp
      iapply bigSepL_nil.2
      iempintro
    refine Entails.trans ?_ (sep_mono hpool ((run_le_pwp (⊤, e, fun v => iprop(⌜φ v⌝))).trans (@wptp_singleton B _ GF _ U _
      Expr State Obs Val _ (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp))
      β d _ _).1))
    iintro ⟨HSI, Ha, Hp, H⟩
    iframe HSI Ha Hp H
  constructor
  · intro es' σ' hsteps e' he'
    obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
    exact fupd_soundness_of_holds (E := ∅) hP (h.trans (bupd_mono (exists_mono fun d =>
      exists_elim fun tk => exists_elim fun interp => exists_elim fun pk =>
        exists_elim fun pinterp => fupd_elim ((start d tk interp pk pinterp).trans
          (@wptp_progress_steps B _ GF _ U _ Expr State Obs Val _
            (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp))
              β d _ _ _ _ _ _ _ _ hn he')))))
  · intro v es' σ' hsteps
    obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
    refine fupd_soundness_of_holds (E := ⊤) hP (h.trans (bupd_mono (exists_mono fun d =>
      exists_elim fun tk => exists_elim fun interp => exists_elim fun pk =>
        exists_elim fun pinterp => fupd_elim ((start d tk interp pk pinterp).trans
          ((@wptp_steps B _ GF _ U _ Expr State Obs Val _
            (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp))
              β d _ _ _ _ _ _ _ hn).trans (fupd_elim ?_))))))
    refine exists_elim fun nt => sep_elim_right.trans ?_
    refine (bigSepL2_cons.1.trans sep_elim_left).trans ?_
    exact @pwp_value_inv B _ GF _ U _ Expr State Obs Val _
      (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d ∅ ⊥ ⊤ v _

end adequacy

/-! ## Limits -/

section limits

/-- An entry that need not begin with a step: an arbitrary proof. -/
abbrev looseEntry (pinterp : K' → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) (φ : K') : iProp B GF :=
  iprop(□ ∀ x, pinterp φ x -∗ W x)

omit [ProgramG B GF State Val] in
theorem looseEntry_mono ⦃W W' : Conf B GF Expr Val → iProp B GF⦄ (hW : ∀ a, W a ⊢ W' a) (φ : K') :
    looseEntry pinterp W φ ⊢ looseEntry pinterp W' φ :=
  intuitionistically_mono <| forall_mono fun x => wand_mono_right <| hW x

/-- The contract that asks for a persistent token and nothing else. -/
abbrev again (pk : PTokens B GF K') (_ : K') (x : Conf B GF Expr Val) : iProp B GF :=
  iprop(⌜toVal x.2.1 = none⌝ ∗ ∃ n φ, pk.tok n φ)

/-- If an entry may be an arbitrary proof, then one deposit proves every postcondition of every
expression that takes one pure step and is not a value then, for instance of one that is stuck
after the step. The entry is proved by a handoff to itself. -/
theorem loose_stuck [Inhabited State] (φ : K') {e' : Expr}
    (hdep : deposits β d pk (looseEntry (again pk)) looseEntry_mono ≤ J)
    (hhand : phandoffs pk (again pk) ≤ J) (hstep : e -ᵖ-> e') (he' : toVal e' = none) :
    ⊢ gwp β d J r g E e Φ := by
  refine Entails.trans ?_ (gwp_deposit_pure hdep φ hstep)
  iintro - %n #Ht
  imodintro
  isplitl
  · iintro !> %x ⟨%hx, -⟩
    iapply ptok_entry hhand hx $$ Ht
    isplitr
    · ipureintro
      exact hx
    iexists n, φ
    iexact Ht
  · iapply ptok_entry hhand he' $$ Ht
    isplitr
    · ipureintro
      exact he'
    iexists n, φ
    iexact Ht

/-- The same when a handoff to a persistent entry is not a call, but a hypothesis that is usable
only after a step of the program. Guarding the handoff does not help, for an entry is run after a
step in any case. -/
theorem loose_stuck_guarded [Inhabited State] (φ : K') {e' : Expr}
    (hdep : deposits β d pk (looseEntry (again pk)) looseEntry_mono ≤ J)
    (hg : ∀ a, phandoff pk (again pk) a ⊢ g a) (hstep : e -ᵖ-> e') (he' : toVal e' = none) :
    ⊢ gwp β d J r g E e Φ := by
  refine Entails.trans ?_ (gwp_deposit_pure hdep φ hstep)
  iintro - %n #Ht
  imodintro
  isplitl
  · iintro !> %x ⟨%hx, -⟩
    iapply gwp_base
    iapply hg
    iexists n, φ
    iframe Ht
    isplitr
    · ipureintro
      exact hx
    iexists n, φ
    iexact Ht
  · iapply gwp_base
    iapply hg
    iexists n, φ
    iframe Ht
    isplitr
    · ipureintro
      exact he'
    iexists n, φ
    iexact Ht

/-- Parking an exclusive entry with no step of the program, as an operation of its own. -/
abbrev parkNow (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) (x : Conf B GF Expr Val) : iProp B GF :=
  iprop(∃ φ, entry interp W φ ∗ ∀ n, tk.tok n φ -∗ W x)

omit [ProgramG B GF State Val] in
theorem parkNow_mono ⦃W W' : Conf B GF Expr Val → iProp B GF⦄ (hW : ∀ a, W a ⊢ W' a)
    (x : Conf B GF Expr Val) : parkNow tk interp W x ⊢ parkNow tk interp W' x :=
  exists_mono fun _ => sep_mono (forall_mono fun _ => wand_mono_right (hW _)) <|
    forall_mono fun _ => wand_mono_right (hW x)

/-- Why entries of either kind are parked only at a physical step. An operation that parks with no
step is a call, hence progress, so that parking a trivial entry for ever proves every expression
that is not a value. -/
theorem parkNow_stuck (hJ : ofConf (parkNow tk interp) parkNow_mono ≤ J) (φ : K)
    (hφ : ∀ x, interp φ x ⊢ False) (he : toVal e = none) : ⊢ gwp β d J r g E e Φ := by
  refine (pure_intro rfl).trans (gwp_cofix (l := fun a => iprop(⌜a = (E, e, Φ)⌝))
    fun g' _ hself a => ?_)
  iintro %ha
  subst ha
  iapply gwp_ofConf (Ψ := Φ) hJ (fun e => e) he subset_refl
  isplitl
  · iexists φ
    isplitl
    · iintro %x Hi
      iexfalso
      iapply hφ x $$ Hi
    · iintro %n -
      iapply gwp_base
      iapply hself
      ipureintro
      rfl
  · iintro %v Hv
    iapply gwp_value $$ Hv

end limits

end NoStepIndex.CallStudy.ParkPersist

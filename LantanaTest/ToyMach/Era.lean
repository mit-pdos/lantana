/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraCut
public import Lantana.ToyMach.Ranks.Invariants
public import Lantana.ToyMach.Ranks.AtWorld

/-! Tests for the crash registry of an era: the guarantees of the era's group, of its link, of
its dead state and, by an era that is over, of the goal of each promise; a secondary at `halt`
whose record guarantees the goal of its promise and keeps the link without it; the primary's
half of the stores after its store, whose snapshot guarantees the goal of the flag's promise; the
power-on on the registry with the events in an invariant and the forked threads' weakest
preconditions assumed; a hart that holds its promise opens the registry, reads its promise's tag
and layer, and closes it; the power thread's loop of power-on and cut on the eras' registries,
with the events in the global invariant on them, apart from the registries' namespace; and the
axioms. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana Lantana.ToyMach
open NoStepIndex (HasRank)
open scoped Lantana.Measure Lantana.TrProp

/-- The namespace of the invariant of the events in the tests of an era's registry. -/
def eraEventsN : Namespace := nroot.@"toyEraTest"

section Era

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]

variable {g : Nat}

/-! ## The guarantees of the era's group -/

/-- The link guarantees its reading. -/
example (tags : OblMap Promise) :
    ⊢@{IProp GF} (eraSpec g).link tags ⊨ₜ
      (eraSpec g : CrashRegistry.Spec Expr State Event GF Promise _).linkSpec tags :=
  (eraSpec g).guar_link tags

/-- The dead state guarantees its reading. -/
example :
    ⊢@{IProp GF} (eraSpec g).dead ⊨ₜ
      (eraSpec g : CrashRegistry.Spec Expr State Event GF Promise _).deadSpec :=
  (eraSpec g).guar_dead

/-- The dead state, the era over, guarantees the goal of each promise. -/
example (t : Promise) :
    ⊢@{IProp GF} (eraSpec g).dead ⊨ₜ
      (eraSpec g : CrashRegistry.Spec Expr State Event GF Promise _).goal t :=
  guar_eraOver_goal g t

/-- The secondary at `halt` records that it has halted: the record guarantees the goal of its
promise and keeps the link when the promise goes. -/
example (γs : EraNames) (c : Idx → Nat) (B : OblIds) (tags : OblMap Promise) (k : OblId)
    (hk : get? tags k = some .secHalts) :
    (∀ (s : GF.I) (R : IPropAt GF s),
      (R.1 ⊨ₜ (eraSpec g : CrashRegistry.Spec Expr State Event GF Promise _).goal .secHalts) -∗
      R.1 -∗ ((eraSpec g).link tags -∗ (eraSpec g).link (delete tags k)) -∗
      wpHartAt γs g .secondary (3 * g + 2) c B .halt) ⊢@{IProp GF}
      wpHartAt γs g .secondary (3 * g + 2) c B .halt := by
  iintro K
  iapply wpHartAt_halted
  iintro #Hh
  iapply K $$ %_ %⟨hartHalted (3 * g + 2) g .secondary, HasRank.fits⟩ [] Hh [Hh]
  · iapply guar_hartHalted_secHalts
  · iapply eraSpec_link_delete_secHalts hk $$ Hh

/-- The primary's half of the stores after its store gives a snapshot, which with the era's
names guarantees the goal of the flag's promise. -/
example (γs : EraNames) :
    eraName g γs ⊢@{IProp GF} storesHalf γs [0, 1] -∗
      storesHalf γs [0, 1] ∗
        ∃ (s : GF.I) (R : IPropAt GF s),
          (R.1 ⊨ₜ (eraSpec g : CrashRegistry.Spec Expr State Event GF Promise _).goal .flagStored) ∗
            R.1 := by
  iintro #Hn Hs
  ihave #Hsn := storesHalf_snap $$ Hs
  iframe Hs
  iexists _, ⟨iprop(eraName g γs ∗ storesSnap γs [0, 1]), HasRank.fits⟩
  isplitr
  · iapply guar_storesSnap_flagStored
  · dsimp only
    iframe Hn Hsn

/-! ## The power-on -/

theorem eraEventsN_subset : (↑eraEventsN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- The power-on on the registry with the events in an invariant: after the step, the caller
hands the forked threads their weakest preconditions at their thread ids and with their bills,
from assumed ones that take the era's certificate, the registry and the threads' promises. -/
example (i : ThreadId) (μ₁ μ₂ μ₃ : Measure) :
    inv eraEventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF} powerVar g false -∗
      (∀ γs γr k₁, isEra g γs -∗ eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ -∗
        wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      (∀ γs γr k₂, CrashRegistry.registry (eraSpec g) γr -∗
        eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ -∗
        wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      (∀ γs γr k₃, eraPromise γr g (3 * g + 3) k₃ (.devPops 0) μ₃ -∗
        wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top) -∗
      (∀ γs γr, eraMirror γs MState.reset -∗ outShare γs (1 : Qp).half.half [] -∗
        powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        wpPower i) -∗
      wpPower i := by
  have hN := eraEventsN_subset
  iintro #Hinv Hp Hw₁ Hw₂ Hd Hw
  iapply wpPower_on_era i g μ₁ μ₂ μ₃ $$ Hp
  iintro %es %_ He
  iinv Hinv with HE Hclose₁
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HE with ⟨%es₀, He'⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera Hμ Ho Hp #R Hm Hp₁ Hp₂ Hp₃
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · iexists _
    iexact He'
  imodintro
  isplitl [Hw₁ Hp₁]
  · iapply Hw₁ $$ Hera Hp₁
  isplitl [Hw₂ Hp₂]
  · iapply Hw₂ $$ R Hp₂
  isplitl [Hd Hp₃]
  · iapply Hd $$ Hp₃
  · iapply Hw $$ Hμ Ho Hp Hm

/-! ## A hart's promise -/

/-- A hart that holds its promise opens the era's registry, reads its
promise's tag from its record and the promise's layer from the registry, and closes the
registry; or finds the era over. -/
example (γr : CrashRegistry.Names) (j : ThreadId) (k : OblId) (t : Promise)
    (μ : Measure) (E : CoPset) (hN : ↑(eraRegN.@g) ⊆ E) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} eraPromise γr g j k t μ -∗
      |={E}=> eraPromise γr g j k t μ ∗
        (Wit.layer k ((eraSpec g : CrashRegistry.Spec Expr State Event GF Promise _).layer t) ∨
          eraOver g) := by
  iintro #R Hp
  imod CrashRegistry.registry_acc ((eraSpec g).regN_subset hN) $$ R with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · unfold eraPromise
    icases Hp with ⟨Hk, Hown, Hkk, HP, W, Hf⟩
    icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
    icases CrashRegistry.layer_lookup ht $$ Ho with ⟨Ho, #W'⟩
    imod Hclose $$ [Ho HL] with -
    · ileft
      iexists tags
      iframe Ho HL
    imodintro
    iframe Hk Hown Hkk HP W Hf
    ileft
    iexact W'
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iframe Hp
    iright
    rw [eraSpec_dead]
    iexact HD

/-! ## The power thread's loop -/

/-- The power thread's loop on the eras' registries, by coinduction: the power-on, then the
cut, with the events in the global invariant on them, whose namespace is apart from the
registries'; the forked threads' weakest preconditions are assumed, from the era's certificate,
the registry and the threads' promises. -/
example (i : ThreadId) (μ₁ μ₂ μ₃ : Measure) :
    inv eventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF}
      □ (∀ g γs γr k₁, isEra g γs -∗ eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ -∗
        wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      □ (∀ g γs γr k₂, CrashRegistry.registry (eraSpec g) γr -∗
        eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ -∗
        wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      □ (∀ g γs γr k₃, eraPromise γr g (3 * g + 3) k₃ (.devPops 0) μ₃ -∗
        wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top) -∗
      ∀ g, powerVar g false -∗ wpPower i := by
  have hN := eventsN_subset
  iintro #Hinv #Hw₁ #Hw₂ #Hd %g Hp
  iapply (wpPower_coind (i := i) (I := fun g => powerVar g false)) $$ [] %g Hp
  iintro !> %gh' %hg #IH %g Hp
  iapply wpPower_on_era i g μ₁ μ₂ μ₃ $$ Hp
  iintro %es %_ He
  iinv Hinv with HE Hclose₁
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HE with ⟨%es₀, He'⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera - - Hp #R Hm Hp₁ Hp₂ Hp₃
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · iexists _
    iexact He'
  imodintro
  isplitl [Hp₁]
  · iapply Hw₁ $$ Hera Hp₁
  isplitl [Hp₂]
  · iapply Hw₂ $$ R Hp₂
  isplitl [Hp₃]
  · iapply Hd $$ Hp₃
  iapply wpPower_cut_era i g γr (⊤ \ ↑eventsN) (eraRegN_subset_diff_eventsN g) $$ R Hm Hp
  iintro %es₁ %_ He₁
  iinv Hinv with HE Hclose₁
  imodintro
  icases HE with ⟨%es₂, He₂⟩
  imod eventsVar_update _ _ (es₁ ++ [.powerOff]) $$ He₁ He₂ with ⟨-, He₁, He₂⟩
  imod Hclose₁ $$ [He₂] with -
  · iexists _
    iexact He₂
  imodintro
  iframe He₁
  iintro Hp -
  iapply IH $$ %(g + 1) Hp

end Era

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.wpPower_on_era' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpPower_on_era

/--
info: 'Lantana.ToyMach.wpPower_cut_era' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpPower_cut_era

/--
info: 'Lantana.ToyMach.eraRegistry_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eraRegistry_start

/--
info: 'Lantana.ToyMach.eraPromise_create' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eraPromise_create

/--
info: 'Lantana.ToyMach.eraSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eraSpec

/--
info: 'Lantana.ToyMach.guar_eraOver_goal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_eraOver_goal

/--
info: 'Lantana.ToyMach.guar_hartHalted_secHalts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_hartHalted_secHalts

/--
info: 'Lantana.ToyMach.guar_storesSnap_flagStored' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_storesSnap_flagStored

end LantanaTest.ToyMach

module

public import NoStepIndex.Extensions.ProgramLogic.Knowledge.Guarded
public import NoStepIndex.Extensions.Model.Knowledge.Monotone

/-! # Retained claims

The retained knowledge of a validity over propositions, and that of a family of claims
(`Claims.retained`). A `retainedWand V i j` takes evidence for `i` to evidence for `j` at every
stage of the retained knowledge, so a proof can capture evidence and resources in it once
(`Lattice.GeneratedRetained.introduce`, `Lattice.retainedWand_intro`). A retained claim runs as a
known one does (`Claims.retained_plain`), is introduced by a guarded proof
(`Claims.retainedWand_of_guarded`, `Claims.generatedRetained_introduce`), and fits at the rank of
its family (`Claims.AtRank.fits_retained`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Iris.ProgramLogic
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {C D : Type _}

/-! ## Evidence transported at every stage -/

namespace Lattice

variable {V : (C → iProp B GF) → C → iProp B GF} {G : C → iProp B GF} {R : iProp B GF}
  {i j k : C}

/-- At every stage of the retained knowledge for `V`, the evidence for `i` gives that for `j`. It
is used once, for it may hold resources. -/
def retainedWand (V : (C → iProp B GF) → C → iProp B GF) (i j : C) : iProp B GF :=
  iprop(∀ t : {X // GeneratedRetained V X}, t.val i -∗ t.val j)

theorem entails_retainedWand_iff :
    (R ⊢ retainedWand V i j) ↔ ∀ X, GeneratedRetained V X → R ∗ X i ⊢ X j :=
  ⟨fun h _ hX => wand_elim (h.trans (forall_elim (⟨_, hX⟩ : {X // GeneratedRetained V X}))),
    fun h => forall_intro fun t => wand_intro (h _ t.property)⟩

theorem GeneratedRetained.retainedWand_apply (hG : GeneratedRetained V G) :
    retainedWand V i j ∗ G i ⊢ G j :=
  entails_retainedWand_iff.mp .rfl _ hG

theorem retainedWand_retained : retainedWand V i j ∗ retained V i ⊢ retained V j :=
  generatedRetained_retained.retainedWand_apply

theorem retainedWand_trans : retainedWand V j k ∗ retainedWand V i j ⊢ retainedWand V i k := by
  apply entails_retainedWand_iff.mpr
  intro X hX
  iintro ⟨⟨Hg, Hf⟩, Hi⟩
  iapply hX.retainedWand_apply (i := j)
  isplitl [Hg]
  · iexact Hg
  · iapply hX.retainedWand_apply $$ [$Hf $Hi]

theorem image_monotone (out : D → C) {A : (C → iProp B GF) → D → iProp B GF}
    (hA : Monotone A) : Monotone fun X => image out (A X) := fun _ _ h =>
  image_le_iff.mpr fun i => Std.le_trans (hA h i) (le_image i)

/-- `GeneratedRetained.build` for a group of rules indexed by `D`: the rule `a` takes `A X a`, which
may hold evidence already introduced, to evidence for `out a`. Several rules may have one output. -/
theorem GeneratedRetained.introduce (out : D → C) {A : (C → iProp B GF) → D → iProp B GF}
    (hA : Monotone A)
    (h : ∀ X, GeneratedRetained V X → (∀ a, A X a ⊢ X (out a)) → ∀ a, A X a ⊢ V X (out a))
    (hG : GeneratedRetained V G) : ∀ a, A G a ⊢ G (out a) :=
  image_le_iff.mp (GeneratedRetained.build (F := fun X => image out (A X)) (V := V)
    (image_monotone out hA)
    (fun X hX ih => image_le_iff.mpr (h X hX (image_le_iff.mp ih))) hG)

/-- The exact condition: the proof has the evidence for `i` or what is valid there, one of the
two. -/
theorem entails_retainedWand_iff_and :
    (R ⊢ retainedWand V i j) ↔ ∀ X, GeneratedRetained V X → R ∗ (X i ∧ V X i) ⊢ V X j := by
  let out := fun _ : Unit => j
  let A := fun (X : C → iProp B GF) (_ : Unit) => iprop(R ∗ X i)
  have hA : Monotone A := fun _ _ h _ => sep_mono_right (h i)
  have law := forall_generatedRetained_apply_le_iff (V := V) (image_monotone out hA)
  rw [entails_retainedWand_iff]
  constructor
  · intro h X hX
    have hj := image_le_iff.mp
      (law.mp (fun Y hY => image_le_iff.mpr (fun _ => h Y hY)) X hX) ()
    unfold retain at hj
    rw [pi_inf_eq] at hj
    exact hj
  · intro h X hX
    refine image_le_iff.mp (law.mpr ?_ X hX) ()
    intro Y hY
    unfold retain
    rw [pi_inf_eq]
    exact image_le_iff.mpr fun _ => h Y hY

theorem retainedWand_intro (h : ∀ X, GeneratedRetained V X → R ∗ X i ⊢ V X j) :
    R ⊢ retainedWand V i j :=
  entails_retainedWand_iff_and.mpr fun X hX => (sep_mono_right and_elim_l).trans (h X hX)

theorem fits_retainedWand {b : Ordinal.{0}} (hV : ∀ X, FitsAll b X → FitsAll b (V X)) :
    Fits b (retainedWand V i j) := by
  apply Fits.forall
  intro t
  have ht := fits_generated hV (GeneratedRetained.generated t.property)
  exact (ht _).wand (ht _)

end Lattice

/-! ## Retained claims -/

namespace Claims
open Lattice (GeneratedRetained retainedWand)

variable {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {A : Claims B GF U Expr Val C} {β : Bound Ordinal.{0}} {J : CallSpec B GF Expr Val}
  {G : C → iProp B GF} {R : iProp B GF} {i j c : C}

variable (A) in
/-- The retained knowledge of a family of claims under `β`. -/
def retained (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val) : C → iProp B GF :=
  Lattice.retained (A.valid β J)

theorem retained_consistent : A.Consistent β J (A.retained β J) :=
  Lattice.retained_consistent (V := A.valid β J)

theorem known_le_retained : A.known β J c ⊢ A.retained β J c :=
  Lattice.known_le_retained (V := A.valid β J) c

theorem retained_plain : A.retained β J c ⊢ A.plain β J (A.retained β J) c :=
  retained_consistent.plain c

theorem retained_wp :
    A.retained β J c ∗ A.pre (A.retained β J) c ⊢
      pwp β (A.dec (A.retained β J)) J ⊥ (A.mask c) (A.expr c) (A.post (A.retained β J) c) :=
  wand_elim retained_plain

variable (A) in
/-- A guarded proof of `j` that captures `R` and the evidence for `i`. -/
theorem retainedWand_of_guarded
    (h : ∀ X, GeneratedRetained (A.valid β J) X → (R ∗ X i) ∗ A.pre X j ⊢
      pwp β (A.dec X) J (A.obligations X) (A.mask j) (A.expr j) (A.post X j)) :
    R ⊢ retainedWand (A.valid β J) i j :=
  Lattice.retainedWand_intro fun X hX => (wand_intro (h X hX)).trans valid_of_guarded

variable (A) in
/-- Guarded proofs of a group of claims that may run each other, each from what `env` gives it. -/
theorem generatedRetained_introduce (out : D → C) {env : (C → iProp B GF) → D → iProp B GF}
    (henv : Lattice.Monotone env)
    (h : ∀ X, GeneratedRetained (A.valid β J) X → (∀ a, env X a ⊢ X (out a)) →
      ∀ a, env X a ∗ A.pre X (out a) ⊢
        pwp β (A.dec X) J (A.obligations X) (A.mask (out a)) (A.expr (out a)) (A.post X (out a)))
    (hG : GeneratedRetained (A.valid β J) G) : ∀ a, env G a ⊢ G (out a) :=
  hG.introduce out henv fun X hX ih a => (wand_intro (h X hX ih a)).trans valid_of_guarded

theorem AtRank.fits_retained {b : Ordinal.{0}} [RankLe (Rank.succ Rank.zero) b]
    [J.PreservesFits b] (hA : A.AtRank b) : FitsAll b (A.retained (.rank b) J) :=
  hA.fits_generated (GeneratedRetained.generated Lattice.generatedRetained_retained)

end Claims

end NoStepIndex

end

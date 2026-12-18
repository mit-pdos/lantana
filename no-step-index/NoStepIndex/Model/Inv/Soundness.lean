module

public import NoStepIndex.Model.Inv.FUpd
public import NoStepIndex.Model.Logic.Own
public import NoStepIndex.Model.Ghost.Base

/-! # Soundness of masked updates

The model half of adequacy. A basic update of a pure fact proves the fact in every logic of
predicates (`Pred.bupd_pure`), so a pure fact proved under a masked update under a bound `β` from
the full mask `NSet.univ` is true, from a premise `Initial β P`: `P` holds in some world together
with every cell under `β` unregistered and the enabled tokens of every name
(`fupd_soundness_of_holds`). The decoder is chosen after a basic update, so that it may read the
ghost names allocated there. The ownership of a valid base is such a premise under every bound
(`initial_ownBase`), so a masked update from it proves its pure facts (`fupd_soundness`). The
adequacy of the program logic is built on `fupd_soundness_of_holds`
(`ProgramLogic/WeakestPre/Adequacy.lean`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA Pred Iris.Std.LawfulSet
open ORA (unit)

universe u v

/-- A basic update of a pure fact proves the fact, in every logic of predicates. -/
theorem Pred.bupd_pure {M : Type _} [UORA M] (φ : Prop) : (iprop(|==> ⌜φ⌝) : Pred M) ⊢ ⌜φ⌝ :=
  fun _ hx => by
    obtain ⟨hv, hf⟩ := Pred.bupd_holds.mp hx
    obtain ⟨_, _, hφ, _⟩ := hf ORA.unit (by rw [ORA.unit_right_id]; exact hv)
    exact ⟨hφ, hv⟩

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The premise of adequacy: `P` holds in some world together with the ghost state of invariants
at its start, no cell under the bound `β` registered and every name enabled. -/
def Initial (β : Bound I) (P : IProp I B GF) : Prop :=
  ∃ w, (iprop(P ∗ pend (below β) ∅ ∗ ownE NSet.univ) : IProp I B GF).holds w

variable {β : Bound I} {d : Label I B GF U → IProp I B GF}

theorem fupd_soundness_of_holds {E : NSet Name} {P : IProp I B GF} {φ : Prop}
    (hP : Initial β P)
    (h : P ⊢ |==> ∃ d : Label I B GF U → IProp I B GF, fupd β d NSet.univ E iprop(⌜φ⌝)) : φ := by
  obtain ⟨w, hw⟩ := hP
  have H : iprop(P ∗ pend (below β) ∅ ∗ ownE NSet.univ) ⊢ (iprop(⌜φ⌝) : IProp I B GF) := by
    unfold fupd at h
    iintro ⟨HP, Hp, HE⟩
    iapply Pred.bupd_pure
    imod h $$ HP with ⟨%d, Hu⟩
    ihave Hw := wsat_of_pend (d := d) $$ Hp
    imod Hu $$ [$Hw $HE] with ⟨_, _, %hφ⟩
    imodintro
    ipureintro
    exact hφ
  exact (Pred.pure_holds.mp (H w hw)).1

/-! ## The initial resource of a run -/

/-- The initial resource of a run under the bound `β`: the base `b`, every cell under `β`
unregistered, and the enabled tokens of every name, at the rank zero. -/
private def initW (b : B) (β : Bound I) : World I B GF :=
  World.base b • (World.ghostIn (F := Over U RegF) (pendAt (below β) ∅) •
    World.point Rank.zero
      (Component.inj (Cells.en NSet.univ : RegF (LabelAt B GF U (Rank.zero : I)))))

private theorem initW_valid {b : B} (hb : ✓ b) :
    ✓ (initW (U := U) b β : World I B GF) := by
  classical
  let f : (s : I) → RegF (LabelAt B GF U s) := fun s =>
    pendAt (below β) ∅ s •
      if s = Rank.zero then (Cells.en NSet.univ : RegF (LabelAt B GF U s)) else unit
  have hf : (World.ghostIn (F := Over U RegF) f : World I B GF) =
      (World.ghostIn (F := Over U RegF) (pendAt (below β) ∅) • World.point Rank.zero
        (Component.inj (Cells.en NSet.univ : RegF (LabelAt B GF U (Rank.zero : I)))) :
          World I B GF) :=
    World.ghostIn_eq_op_point (by dsimp only [f]; rw [ite_eq_left rfl])
      (fun s hs => by dsimp only [f]; rw [ite_eq_right hs, unit_right_id])
  rw [initW, ← hf, World.base_op_ghostIn_valid_iff]
  refine ⟨hb, fun r i => ?_⟩
  have hp : ✓ ((pendAt (below β) ∅ r : RegF (LabelAt B GF U r)) i •
      (Cell.en : Cell (LabelAt B GF U r))) := by
    rw [pendAt, Cells.pend_apply]
    by_cases hS : i ∈ namesAt (below β) r
    · rw [ite_eq_left ⟨hS, fun h => mem_empty (mem_namesAt.1 h)⟩]
      exact Cell.fresh_op_en_valid
    · rw [ite_eq_right (fun h => hS h.1), unit_left_id]
      exact valid_op_right _ _ Cell.fresh_op_en_valid
  dsimp only [f]
  rw [DiscreteFun.op_apply]
  by_cases hr : r = Rank.zero
  · rw [ite_eq_left hr, Cells.en_apply, ite_eq_left (NSet.mem_univ i)]
    exact hp
  · rw [ite_eq_right hr, DiscreteFun.unit_apply, unit_right_id]
    exact valid_op_left hp

/-- The ownership of a valid base is initial under every bound. -/
theorem initial_ownBase {b : B} (hb : ✓ b) : Initial (U := U) β (ownBase b : IProp I B GF) :=
  ⟨initW (U := U) b β,
    ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩⟩

theorem fupd_soundness_mask {E : NSet Name} {b : B} (hb : ✓ b) {φ : Prop}
    (h : ownBase b ⊢ fupd β d NSet.univ E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds (initial_ownBase hb) (bupd_exists_intro_trans d h)

/-- Adequacy of masked updates: a pure fact proved under a masked update under a bound from the
full mask, from the ownership of a valid base, is true. -/
theorem fupd_soundness {b : B} (hb : ✓ b) {φ : Prop}
    (h : ownBase b ⊢ fupd β d NSet.univ NSet.univ iprop(⌜φ⌝)) : φ :=
  fupd_soundness_mask hb h

end NoStepIndex

end

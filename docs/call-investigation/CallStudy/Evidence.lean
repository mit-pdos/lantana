import CallStudy.Exact

/-! A program may select its own representation for saved work.
Induct on ways to construct evidence. Coinduct on its execution. -/
noncomputable section
namespace NoStepIndex.CallStudy.Evidence
open Lattice
open Std (le_of_eq le_antisymm le_trans le_refl)

section Order
variable {L : Type _} [CompleteLattice L] {F V : L → L} {S : L → Prop}

/-- In a closed development only the chosen interpretation matters. -/
theorem fixed_program (mono : Monotone F) (check : F (lfp F) ≤ V (lfp F)) :
    Consistent V (lfp F) :=
  le_trans (le_of_eq (lfp_unfold mono)) check

/-- A separately verifiable collection of introduction rules. A client may
assume these same rules for assembling tokens at the proposed world. -/
structure Library (S : L → Prop) (V F : L → L) : Prop where
  mono : Monotone F
  preserve : ∀ x, S x → S (F x)
  check : ∀ x, S x → F x ≤ x → F x ≤ V x

def rules (S : L → Prop) (V : L → L) (x : L) : L :=
  sSup fun a => ∃ F, Library S V F ∧ F x = a

def accepts (S : L → Prop) (V : L → L) (x : L) := ∀ F, Library S V F → F x ≤ x

def saved (S : L → Prop) (V : L → L) := lfp (rules S V)

theorem Library.inside (h : Library S V F) (x) : F x ≤ rules S V x :=
  le_sSup ⟨F, h, rfl⟩

theorem accepts_iff {x} : accepts S V x ↔ rules S V x ≤ x := by
  constructor
  · exact fun h => sSup_le fun _ ⟨F, ok, e⟩ => e ▸ h F ok
  · exact fun h _ ok => le_trans (ok.inside _) h

theorem increasing : Monotone (rules S V) :=
  fun _ _ h => sSup_le fun _ ⟨_, ok, e⟩ => e ▸ le_trans (ok.mono h) (ok.inside _)

theorem assemble : accepts S V (saved S V) :=
  accepts_iff.mpr (lfp_fold increasing)

theorem least {x} (h : accepts S V x) : saved S V ≤ x :=
  lfp_ind (accepts_iff.mp h)

theorem Library.link {T} (h : Library S V F) (g : Library S V T)
    (join : ∀ x y, S x → S y → S (x ⊔ y)) :
    Library S V (fun x => F x ⊔ T x) where
  mono _ _ sub := sup_le_sup (h.mono sub) (g.mono sub)
  preserve x hx := join _ _ (h.preserve x hx) (g.preserve x hx)
  check x hx closed := sup_le (h.check x hx (le_trans le_sup_left closed))
    (g.check x hx (le_trans le_sup_right closed))

/-- Fitting at a fixed rank is closed under arbitrary joins. -/
def Joins (S : L → Prop) := ∀ s, (∀ x, s x → S x) → S (sSup s)

variable (joins : Joins S)
include joins

theorem universal : Library S V (rules S V) where
  mono := increasing
  preserve x hx := joins _ fun _ ⟨_, ok, e⟩ => e ▸ ok.preserve x hx
  check x hx cl := sSup_le fun _ ⟨F, ok, e⟩ =>
    e ▸ ok.check x hx ((accepts_iff.mpr cl) F ok)

theorem fits : S (saved S V) :=
  lfp_mem_of_sSup_closed increasing joins (universal joins).preserve

theorem sound : Consistent V (saved S V) :=
  fixed_program increasing ((universal joins).check _ (fits joins) (lfp_fold increasing))

/-- Verify a new group of rules using any previously verified libraries
and the introduction rules of this group. The registry is already fixed. -/
theorem extend (mono : Monotone F) (pres : ∀ x, S x → S (F x))
    (check : ∀ x, S x → accepts S V x → F x ≤ x → F x ≤ V x) :
    F (saved S V) ≤ saved S V := by
  let T := fun x => rules S V x ⊔ F x
  have ok : Library S V T := by
    refine ⟨fun _ _ sub => sup_le_sup (increasing sub) (mono sub), ?_, ?_⟩
    · intro x hx
      exact joins _ fun _ h => Or.elim h
        (fun e => e.symm ▸ (universal joins (V := V)).preserve x hx)
        (fun e => e.symm ▸ pres x hx)
    · intro x hx h
      have old : rules S V x ≤ x := le_trans le_sup_left h
      exact sup_le ((universal joins).check x hx old)
        (check x hx (accepts_iff.mpr old) (le_trans le_sup_right h))
  exact le_trans le_sup_right (assemble T ok)

end Order
end NoStepIndex.CallStudy.Evidence

import NoStepIndex.Tower.Invariants
import NoStepIndex.Inv.WorldOrder

/-! # The order on the worlds of the tower

The order on worlds (`NoStepIndex/Inv/WorldOrder.lean`) instantiated in the tower, at the
domains built from cuts (`cut b`, the names of rank below `b`) and namespaces of one rank
(`nspace r N`), and at the decoders `dec D` (`NoStepIndex/Tower/Decoder.lean`).

* The domains: a cut is contained in every larger cut (`cut_mono`), a namespace of rank `r` in
  every cut above `r` (`nspace_subset_cut`), and so is the *host* domain `cut r ∪ nspace r N` of
  an invariant of rank `r` (`union_cut_nspace_subset_cut`).
* The locality of the decoder in the tower: a name admits only the labels of its own rank, and a
  native label decodes the same way under every interpretation `D` of the application labels. So
  over a domain below `b`, the decoders `dec D` and `dec D'` agree as soon as `D` and `D'` agree
  on the application labels of the ranks below `b` (`decAgree_dec_of_subset`, `decAgree_dec`).
* The resulting extensions of worlds: a larger cut (`subWorld_cut`), a larger cut with an
  interpretation that agrees below the smaller one (`subWorld_cut_dec`), and a cut above the host
  domain of an invariant (`subWorld_host`, `subWorld_host_dec`).

The order on worlds and the locality of the decoder are the metatheory behind the level layer
(`NoStepIndex/Tower/Level.lean`); a program proof uses levels and interfaces. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Registry

universe u

/-! ## Domains -/

section domains

variable {I : Type u} [Rank I] {r b : I} {N : Name → Prop}

/-- The host domain of an invariant of rank `r` (the cut at `r` and a namespace of rank `r`) is
in every cut above `r`. -/
theorem union_cut_nspace_subset_cut (h : r < b) :
    NSet.Subset (NSet.union (cut r) (nspace r N)) (cut b) :=
  fun k hk => hk.elim (fun hk => cut_mono (Rank.le_of_lt h) k hk) (nspace_subset_cut h k)

end domains

/-! ## Locality of the decoder in the tower -/

section decoder

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}
  {D D' : (r : I) → U (Carrier B U r) → IProp I B U} {S : NSet (IName I)} {r b : I}

/-- Over a domain below `b`, the decoders of two interpretations that agree on the application
labels of the ranks below `b` agree: a name admits only the labels of its own rank, and native
labels decode the same way under every interpretation. -/
theorem decAgree_dec_of_subset (hS : NSet.Subset S (cut b))
    (h : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u) : DecAgree S (dec D) (dec D') := by
  intro k c hk ha
  obtain ⟨s, x⟩ := c
  have hs : s < b := by
    rw [show s = k.1 from admits_iff.mp ha]
    exact hS k hk
  cases x with
  | inl p => exact .rfl
  | inr u => exact h s hs u

/-- Over the cut at `b`, the decoders of two interpretations that agree on the application
labels of the ranks below `b` agree. -/
theorem decAgree_dec (h : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u) :
    DecAgree (cut b) (dec D) (dec D') :=
  decAgree_dec_of_subset (NSet.Subset.refl _) h

end decoder

/-! ## Extensions of the worlds of the tower -/

section subWorld

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}
  {D D' : (r : I) → U (Carrier B U r) → IProp I B U} {d : Label I B U → IProp I B U}
  {r b b' : I} {N : Name → Prop}

/-- A larger cut, at the same decoder, extends a cut. -/
theorem subWorld_cut (h : b ≤ b') : SubWorld (cut b) d (cut b') d :=
  .of_subset (cut_mono h)

/-- A larger cut, at the decoder of an interpretation that agrees on the application labels of
the ranks below the smaller cut, extends a cut. -/
theorem subWorld_cut_dec (h : b ≤ b') (hD : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u) :
    SubWorld (cut b) (dec D) (cut b') (dec D') :=
  .of_subset_decAgree (cut_mono h) (decAgree_dec hD)

/-- A cut above `r`, at the same decoder, extends the host domain of an invariant of rank
`r`. -/
theorem subWorld_host (h : r < b) :
    SubWorld (NSet.union (cut r) (nspace r N)) d (cut b) d :=
  .of_subset (union_cut_nspace_subset_cut h)

/-- A cut above `r`, at the decoder of an interpretation that agrees on the application labels
of the ranks up to `r`, extends the host domain of an invariant of rank `r`. -/
theorem subWorld_host_dec (h : r < b) (hD : ∀ s, s ≤ r → ∀ u, D s u ⊣⊢ D' s u) :
    SubWorld (NSet.union (cut r) (nspace r N)) (dec D) (cut b) (dec D') :=
  .of_subset_decAgree (union_cut_nspace_subset_cut h)
    (decAgree_dec_of_subset (union_cut_nspace_subset_cut (Rank.lt_succ r))
      fun s hs => hD s (Rank.lt_succ_iff.mp hs))

end subWorld

end NoStepIndex

end

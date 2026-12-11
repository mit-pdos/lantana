import NoStepIndex.Fixpoint.Simulation
import NoStepIndex.Fixpoint.Antitone

/-! # Consistent knowledge

The order-theoretic content of `docs/consistent-knowledge.md`: how a specification that refers
to itself is given a meaning when the reference is not monotone. Nothing here mentions a logic
or a program.

A complete lattice `L` of *knowledges*, an operator `V : L → L` with no law (`V y`: what is
*valid at* the knowledge `y`), and a set `A` of *admissible* knowledges.

* `Consistent V x`, `x ≤ V x`: everything in `x` is valid at `x`. Consistent knowledges have no
  join in general (`exists_consistent_no_upper_bound`), and `V` need not have a fixed point.
* `Robust A V x`: `x ≤ V y` at every admissible `y` above `x`. Robust knowledges are closed
  under arbitrary joins with no law of `V` (`Robust.sSup`, `Robust.sup`: knowledges that were
  justified separately are justified together), so there is a greatest one, `known A V`
  (`robust_known`, `Robust.le_known`, `known_eq_sSup`). It is the greatest fixed point of the
  *robust form* `robust A V x = ⨅ {V y | A y, x ≤ y}`, which is monotone whatever `V` is
  (`robust_monotone`); with every knowledge admissible the robust form is the monotone envelope
  `env V` of `NoStepIndex/Fixpoint/Lattice.lean` (`robust_true`).
* A *global knowledge* (`Global A V y`) is an admissible knowledge above `known A V`. What is
  known is what is valid at every global knowledge (`known_eq_sInf`): `known A V ≤ V y` for
  every global `y` (`Global.known_le_apply`), and `z ≤ known A V` when `z ≤ V y` for every
  global `y` (`le_known`); coinduction lets the candidate assume itself (`known_coind`). If
  `known A V` is admissible it is the least global knowledge (`Global.self`) and it is
  consistent (`known_consistent`). It is admissible when the admissible knowledges are closed
  under meets and `V` preserves them (`known_mem`).
* The *generated* knowledges (`Generated V`), the least class that is closed under `V` and
  under meets, are the canonical class of admissible knowledges. Among them every knowledge is
  global (`Generated.global`), and what is known is the least of them
  (`known_generated_eq_sInf`), so it is consistent with no hypothesis
  (`known_generated_consistent`). A generated knowledge has every property that `V` and meets
  preserve (`Generated.mem`), and among the classes that are closed under `V` and meets the
  generated one knows the most (`known_le_known_generated`). For a monotone `V` it gives the
  greatest fixed point (`known_generated_eq_gfp`). The logic uses this class and has no
  parameter for it (`NoStepIndex/Fixpoint/BIKnowledge.lean`).
* The three regimes. If `V` is monotone, robust is consistent and `known` is the greatest fixed
  point (`known_eq_gfp`); `known` is a fixed point of `V` as soon as `V` is monotone on the
  global knowledges (`known_eq_apply`). If `V` is antitone, `known` is `V ⊤`, what is valid at
  every knowledge (`known_of_antitone`): for negative self-reference alone the tool is the
  anchored fixed point of `NoStepIndex/Fixpoint/Antitone.lean`, which is a consistent knowledge
  (`Anchored.consistent`: its internal compatibility) that is exact and contains what is known
  (`Anchored.known_le`). For an operator of mixed
  variance `fun x => W x x`, `known` contains the greatest fixed point of the polarized
  approximation `fun x => W x ⊤` (`gfp_le_known_of_mixed`), strictly in general
  (`exists_gfp_ne_known_of_mixed`): replacing every occurrence of the knowledge by the parameter
  is better than replacing the negative ones. In general `known A V` is not a fixed point
  (`exists_gfp_env_ne`).
* Strata. For a triangular validity `tri V₁ V₂ (y₁, y₂) = (V₁ y₁, V₂ y₁ y₂)` the knowledge of
  the first component is closed first and the second is taken at it:
  `(known A₁ V₁, known A₂ (V₂ (known A₁ V₁)))` is consistent (`tri_consistent`) and contains
  the greatest robust knowledge of the product (`known_tri_fst`, `known_tri_snd_le`), strictly
  in general (`exists_known_tri_snd_ne`): a lower stratum is known exactly, not robustly. (This
  comparison is for componentwise classes of admissible knowledges. With the generated classes
  both knowledges are consistent and neither contains the other in general,
  `exists_known_generated_tri_snd_not_le`, `exists_known_generated_tri_snd_not_ge`.) Along
  a well-founded order this is `knownStrat` (`knownStrat_eq`, `knownStrat_consistent`,
  `knownStrat_generated_consistent`). If no
  stratum mentions itself the stratified knowledge is the unique solution
  (`knownStrat_eq_of_const`, `eq_knownStrat_of_const`): recursion on the rank.
* Closing. A judgment relative to a knowledge has moves that the knowledge licenses. It is a
  greatest fixed point, in general up to a closure (`gpaco`, `NoStepIndex/Fixpoint/GPaco.lean`).
  If one step of the relative judgment from itself is a plain judgment that may assume the
  relative judgment as a guarded hypothesis (the *licence law*), the relative judgment is a
  plain one (`gpaco_bot_le_gpaco_bot_of_apply_le`, which is simulation at the identity,
  `gpaco_bot_sim`; `Consistent.sound`): coinduction, and the step is the guard. The linking
  theorem of the program logic is this theorem under a change of world (`pwp_bot_sim`,
  `pwp_link`), and an implementation of an interface is its licence law. The plain case, where
  a licensed move is one plain step, is `gfp_le_gfp_of_apply_le`. For a judgment that is a
  least fixed point there is no such closing; a well-founded order on the claims replaces it
  (`measured`, `le_of_le_measured`): a claim is valid under the hypothesis that the claims
  below it are, and induction on the order closes. -/

namespace NoStepIndex
namespace Lattice

/-! ## Robust knowledge -/

section Robust
variable {L : Type _} [CompleteLattice L] {A A' : L → Prop} {V V' : L → L} {x y z : L}

/-- The knowledge `x` is *consistent* for the validity `V`: everything in `x` is valid at `x`
(a post-fixed point; `V` has no law). -/
def Consistent (V : L → L) (x : L) : Prop := x ≤ V x

/-- The knowledge `x` is *robust* for `V` among the admissible knowledges `A`: it is valid at
every admissible knowledge above it. -/
def Robust (A : L → Prop) (V : L → L) (x : L) : Prop := ∀ y, A y → x ≤ y → x ≤ V y

/-- The *robust form* of `V`: at `x`, the meet of the values of `V` at the admissible knowledges
above `x`. The knowledge `x` occurs only as a lower bound, so the robust form is monotone
whatever `V` is. -/
def robust (A : L → Prop) (V : L → L) (x : L) : L := sInf fun z => ∃ y, A y ∧ x ≤ y ∧ V y = z

theorem robust_le_apply (hy : A y) (h : x ≤ y) : robust A V x ≤ V y := sInf_le ⟨y, hy, h, rfl⟩

theorem le_robust (h : ∀ y, A y → x ≤ y → z ≤ V y) : z ≤ robust A V x :=
  le_sInf fun _ ⟨y, hy, hxy, e⟩ => e ▸ h y hy hxy

/-- The robust form is monotone, with no law of `V`. -/
theorem robust_monotone (A : L → Prop) (V : L → L) : Monotone (robust A V) :=
  fun _ _ h => le_robust fun _ hy hxy => robust_le_apply hy (le_trans h hxy)

/-- A knowledge is robust exactly when it is a post-fixed point of the robust form. -/
theorem robust_iff : Robust A V x ↔ x ≤ robust A V x :=
  ⟨fun h => le_robust h, fun h _ hy hxy => le_trans h (robust_le_apply hy hxy)⟩

/-- With every knowledge admissible the robust form is the monotone envelope. -/
theorem robust_true (V : L → L) : robust (fun _ => True) V = env V :=
  funext fun _ => le_antisymm (le_env fun _ h => robust_le_apply trivial h)
    (le_robust fun _ _ h => env_le_apply V h)

/-- A robust knowledge that is admissible is consistent. -/
theorem Robust.consistent (h : Robust A V x) (hx : A x) : Consistent V x := h x hx (le_refl x)

/-- Modularity: a join of robust knowledges is robust, with no law of `V`. -/
theorem Robust.sSup {s : L → Prop} (h : ∀ x, s x → Robust A V x) : Robust A V (sSup s) :=
  fun y hy hsy => sSup_le fun x hx => h x hx y hy (le_trans (le_sSup hx) hsy)

/-- Modularity, for two knowledges. -/
theorem Robust.sup (hx : Robust A V x) (hz : Robust A V z) : Robust A V (x ⊔ z) :=
  fun y hy h => sup_le (hx y hy (le_trans le_sup_left h)) (hz y hy (le_trans le_sup_right h))

/-- The empty knowledge is robust. -/
theorem Robust.bot : Robust A V (⊥ : L) := fun _ _ _ => bot_le _

/-- Fewer admissible knowledges: more is robust. -/
theorem Robust.mono_adm (h : Robust A V x) (hA : ∀ y, A' y → A y) : Robust A' V x :=
  fun y hy hxy => h y (hA y hy) hxy

/-- A weaker validity: more is robust. -/
theorem Robust.mono_valid (h : Robust A V x) (hV : ∀ y, A y → V y ≤ V' y) : Robust A V' x :=
  fun y hy hxy => le_trans (h y hy hxy) (hV y hy)

/-! ## The greatest robust knowledge -/

/-- What is *known*: the greatest robust knowledge, the greatest fixed point of the robust
form. -/
def known (A : L → Prop) (V : L → L) : L := gfp (robust A V)

/-- What is known is a fixed point of the robust form. -/
theorem known_unfold : known A V = robust A V (known A V) := gfp_unfold (robust_monotone A V)

/-- What is known is robust. -/
theorem robust_known : Robust A V (known A V) := robust_iff.2 (le_of_eq known_unfold)

/-- Every robust knowledge is known. -/
theorem Robust.le_known (h : Robust A V x) : x ≤ known A V := gfp_coind (robust_iff.1 h)

/-- What is known is the join of the robust knowledges. -/
theorem known_eq_sSup : known A V = sSup (Robust A V) :=
  congrArg sSup (funext fun _ => propext robust_iff.symm)

/-- A *global knowledge*: an admissible knowledge above what is known. -/
structure Global (A : L → Prop) (V : L → L) (y : L) : Prop where
  /-- A global knowledge is admissible. -/
  adm : A y
  /-- A global knowledge contains what is known. -/
  known_le : known A V ≤ y

/-- Elimination: what is known is valid at every global knowledge. -/
theorem Global.known_le_apply (h : Global A V y) : known A V ≤ V y :=
  robust_known y h.adm h.known_le

/-- Introduction: what is valid at every global knowledge is known. -/
theorem le_known (h : ∀ y, Global A V y → z ≤ V y) : z ≤ known A V :=
  le_trans (le_robust fun y hy hxy => h y ⟨hy, hxy⟩) (ge_of_eq known_unfold)

/-- Coinduction: a knowledge is known if it is valid at every global knowledge that contains
it. -/
theorem known_coind (h : ∀ y, Global A V y → x ≤ y → x ≤ V y) : x ≤ known A V :=
  gfp_coind_strong (robust_monotone A V) <| le_robust fun y hy hxy =>
    h y ⟨hy, le_trans le_sup_right hxy⟩ (le_trans le_sup_left hxy)

/-- What is known is what is valid at every global knowledge. -/
theorem known_eq_sInf : known A V = sInf fun z => ∃ y, Global A V y ∧ V y = z :=
  le_antisymm (le_sInf fun _ ⟨_, hy, e⟩ => e ▸ hy.known_le_apply)
    (le_known fun y hy => sInf_le ⟨y, hy, rfl⟩)

/-- If what is known is admissible, it is the least global knowledge. -/
theorem Global.self (h : A (known A V)) : Global A V (known A V) := ⟨h, le_refl _⟩

/-- If what is known is admissible, it is consistent. -/
theorem known_consistent (h : A (known A V)) : Consistent V (known A V) :=
  (Global.self h).known_le_apply

/-- The robust form has every property that is closed under meets and that `V` has at the
admissible knowledges. -/
theorem robust_mem {S : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s))
    (hV : ∀ y, A y → S (V y)) (x : L) : S (robust A V x) :=
  hS _ fun _ ⟨y, hy, _, e⟩ => e ▸ hV y hy

/-- What is known has every property that is closed under meets and that `V` has at the
admissible knowledges. With `S := A`: if the admissible knowledges are closed under meets and
`V` preserves them, what is known is admissible. -/
theorem known_mem {S : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s))
    (hV : ∀ y, A y → S (V y)) : S (known A V) := by
  rw [known_unfold]; exact robust_mem hS hV _

/-- What is known grows when fewer knowledges are admissible and validity is weaker. -/
theorem known_mono (hA : ∀ y, A' y → A y) (hV : ∀ y, A' y → V y ≤ V' y) :
    known A V ≤ known A' V' :=
  (robust_known.mono_adm hA).mono_valid hV |>.le_known

/-! ## The generated knowledges: the canonical admissible class -/

/-- The knowledges *generated* by `V`: the least class that is closed under `V` and under
arbitrary meets (it contains `⊤`, the empty meet). It is the least class of admissible
knowledges for which `known_mem` shows that what is known is admissible. -/
inductive Generated (V : L → L) : L → Prop
  /-- What is valid at a generated knowledge is generated. -/
  | apply {y : L} : Generated V y → Generated V (V y)
  /-- A meet of generated knowledges is generated. -/
  | sInf {s : L → Prop} : (∀ y, s y → Generated V y) → Generated V (sInf s)

/-- Every generated knowledge contains what is known among the generated knowledges. -/
theorem Generated.known_le (h : Generated V y) : known (Generated V) V ≤ y := by
  induction h with
  | apply hy ih => exact robust_known _ hy ih
  | sInf _ ih => exact le_sInf ih

/-- Among the generated knowledges every one is global: the global knowledges are the generated
ones. -/
theorem Generated.global (h : Generated V y) : Global (Generated V) V y := ⟨h, h.known_le⟩

/-- What is known among the generated knowledges is valid at each of them. -/
theorem Generated.known_le_apply (h : Generated V y) : known (Generated V) V ≤ V y :=
  h.global.known_le_apply

/-- What is known among the generated knowledges is generated. -/
theorem generated_known : Generated V (known (Generated V) V) :=
  known_mem (fun _ h => .sInf h) fun _ h => .apply h

/-- What is known among the generated knowledges is the least of them: the meet of the class. -/
theorem known_generated_eq_sInf : known (Generated V) V = sInf (Generated V) :=
  le_antisymm (le_sInf fun _ h => h.known_le) (sInf_le generated_known)

/-- **What is known among the generated knowledges is consistent**, with no hypothesis. -/
theorem known_generated_consistent : Consistent V (known (Generated V) V) :=
  known_consistent generated_known

/-- A class that is closed under meets and under `V` contains the generated knowledges: a
property that meets and `V` preserve holds of every generated knowledge. -/
theorem Generated.mem (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (Lattice.sInf s))
    (hV : ∀ y, A y → A (V y)) (h : Generated V y) : A y := by
  induction h with
  | apply _ ih => exact hV _ ih
  | sInf _ ih => exact hS _ ih

/-- **The generated knowledges know the most.** Among the classes of admissible knowledges that
are closed under meets and under `V`, the generated one has the greatest knowledge. -/
theorem known_le_known_generated (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (sInf s))
    (hV : ∀ y, A y → A (V y)) : known A V ≤ known (Generated V) V :=
  known_mono (fun _ h => h.mem hS hV) fun _ _ => le_refl _

/-- For a monotone validity, what is known among the generated knowledges is the greatest fixed
point. -/
theorem known_generated_eq_gfp (hV : Monotone V) : known (Generated V) V = gfp V := by
  refine le_antisymm (gfp_coind known_generated_consistent) ?_
  rw [known_generated_eq_sInf]
  refine le_sInf fun y hy => ?_
  induction hy with
  | apply _ ih => exact le_trans (gfp_unfold_le hV) (hV ih)
  | sInf _ ih => exact le_sInf ih

/-! ## The three regimes -/

/-- For a monotone validity, an admissible knowledge is robust exactly when it is consistent. -/
theorem robust_iff_consistent (hV : Monotone V) (hx : A x) : Robust A V x ↔ Consistent V x :=
  ⟨fun h => h.consistent hx, fun h _ _ hxy => le_trans h (hV hxy)⟩

/-- Positive self-reference: for a monotone validity what is known is the greatest fixed
point. -/
theorem known_eq_gfp (hV : Monotone V) : known (fun _ => True) V = gfp V := by
  rw [known, robust_true, env_eq_of_monotone hV]

/-- What is known is a fixed point of `V` as soon as `V` is monotone on the global
knowledges. -/
theorem known_eq_apply (hA : A (known A V))
    (hV : ∀ y, Global A V y → V (known A V) ≤ V y) : known A V = V (known A V) :=
  le_antisymm (known_consistent hA) (le_known hV)

/-- For an antitone validity the robust form is constant. -/
theorem robust_of_antitone (hV : Antitone V) (x : L) : robust (fun _ => True) V x = V ⊤ :=
  le_antisymm (robust_le_apply trivial (le_top x)) (le_robust fun y _ _ => hV (le_top y))

/-- Negative self-reference: for an antitone validity what is known is what is valid at every
knowledge. -/
theorem known_of_antitone (hV : Antitone V) : known (fun _ => True) V = V ⊤ := by
  rw [known, show robust (fun _ => True) V = fun _ => V ⊤ from funext (robust_of_antitone hV)]
  exact gfp_const _

/-- The greatest knowledge is generated: the empty meet. -/
theorem generated_top : Generated V ⊤ := .sInf (s := fun _ => False) fun _ h => h.elim

/-- **An anchored knowledge is consistent.** The internal compatibility of an anchored fixed
point (`NoStepIndex/Fixpoint/Antitone.lean`, note 3) is consistency: the exact solutions of an
antitone validity above a set of tests are consistent knowledges obtained without the robust
quantifier. -/
theorem Anchored.consistent {t d : L} (h : Anchored V t d) : Consistent V d := h.compatible

/-- **An anchored knowledge contains what is known.** For an antitone validity what is known
is below `V ⊤`, what is valid at every knowledge, and an anchored knowledge contains everything
that passes its tests. So the robust construction is of no use for negative self-reference,
and an anchored fixed point is not robust in general: it is consistent because it is exact. -/
theorem Anchored.known_le {t d : L} (hV : Antitone V) (hA : A ⊤) (h : Anchored V t d) :
    known A V ≤ d :=
  le_trans (robust_known ⊤ hA (le_top _)) (le_trans (hV (le_top t)) h.sufficient)

/-- A constant validity is what is known. -/
theorem known_const (c : L) : known (fun _ => True) (fun _ => c) = c := by
  rw [known_eq_gfp fun _ _ _ => le_refl c]; exact gfp_const c

/-- Mixed self-reference: for `W` monotone in its first argument and antitone in its second,
what is known for `fun x => W x x` contains the greatest fixed point of the polarized
approximation `fun x => W x ⊤`, in which the negative occurrence knows everything. -/
theorem gfp_le_known_of_mixed {W : L → L → L} (h₁ : ∀ y, Monotone fun x => W x y)
    (h₂ : ∀ x, Antitone (W x)) :
    gfp (fun x => W x ⊤) ≤ known (fun _ => True) fun x => W x x :=
  Robust.le_known fun y _ hy =>
    le_trans (gfp_unfold_le (h₁ ⊤)) (le_trans (h₁ ⊤ hy) (h₂ y (le_top y)))

end Robust

/-! ## Replacing every occurrence is better than replacing the negative ones

On the sets of Booleans let `W x y` hold of `true` when `false ∈ y` implies `false ∈ x`. The
validity `fun x => W x x` holds of `true` at every knowledge, so `true` is known. The polarized
approximation `fun x => W x ⊤` holds of `true` only if `false ∈ x`, and `false` is never in it,
so its greatest fixed point is empty: the positive and the negative occurrence of the knowledge
must be instantiated together for the claim to be seen as valid. -/

/-- The inclusion `gfp_le_known_of_mixed` can be strict. -/
theorem exists_gfp_ne_known_of_mixed :
    ∃ W : (Bool → Prop) → (Bool → Prop) → Bool → Prop,
      (∀ y, Monotone fun x => W x y) ∧ (∀ x, Antitone (W x)) ∧
        gfp (fun x => W x ⊤) ≠ known (fun _ => True) fun x => W x x := by
  refine ⟨fun x y b => b = true ∧ (y false → x false),
    fun _ _ _ h _ hb => ⟨hb.1, fun hy => h false (hb.2 hy)⟩,
    fun _ _ _ h _ hb => ⟨hb.1, fun hy => hb.2 (h false hy)⟩, fun e => ?_⟩
  have hV : (fun x : Bool → Prop => fun b => b = true ∧ (x false → x false)) =
      fun _ b => b = true :=
    funext fun _ => funext fun _ => propext ⟨And.left, fun h => ⟨h, id⟩⟩
  rw [hV, known_const] at e
  have hmono : Monotone fun x : Bool → Prop =>
      fun b => b = true ∧ ((⊤ : Bool → Prop) false → x false) :=
    fun _ _ h _ hb => ⟨hb.1, fun hy => h false (hb.2 hy)⟩
  have ht : gfp (fun x : Bool → Prop =>
      fun b => b = true ∧ ((⊤ : Bool → Prop) false → x false)) true := e ▸ rfl
  have hf := (gfp_unfold_le hmono true ht).2 (set_top_iff.2 trivial)
  exact Bool.noConfusion (gfp_unfold_le hmono false hf).1

/-! ## Consistent knowledges have no join

On the sets of Booleans let `b` be valid at `y` when the other Boolean is not in `y`. Each
singleton is consistent and no knowledge that contains both is: there is no greatest consistent
knowledge, and consistency of the parts says nothing of the whole. Robustness is the notion
that is closed under joins. -/

/-- Two consistent knowledges with no consistent upper bound. -/
theorem exists_consistent_no_upper_bound :
    ∃ (V : (Bool → Prop) → Bool → Prop) (x y : Bool → Prop),
      Consistent V x ∧ Consistent V y ∧ ∀ z, x ≤ z → y ≤ z → ¬Consistent V z := by
  refine ⟨fun y b => ¬y (!b), (· = true), (· = false), ?_, ?_, ?_⟩
  · intro b hb; subst hb; simp
  · intro b hb; subst hb; simp
  · intro z hx hy hz
    exact hz true (hx true rfl) (hy false rfl)

/-! ## Strata -/

section Triangular
variable {L M : Type _} [CompleteLattice L] [CompleteLattice M]
variable {A₁ : L → Prop} {A₂ : M → Prop} {V₁ : L → L} {V₂ : L → M → M}

/-- A triangular validity on a product: the first component does not mention the second. -/
def tri (V₁ : L → L) (V₂ : L → M → M) (p : L × M) : L × M := (V₁ p.1, V₂ p.1 p.2)

/-- Admissibility on a product, componentwise. -/
def prodAdm (A₁ : L → Prop) (A₂ : M → Prop) (p : L × M) : Prop := A₁ p.1 ∧ A₂ p.2

/-- The first component of what is known for a triangular validity is what is known for the
first component alone. -/
theorem known_tri_fst (h₂ : A₂ ⊤) :
    (known (prodAdm A₁ A₂) (tri V₁ V₂)).1 = known A₁ V₁ :=
  le_antisymm
    (Robust.le_known fun y hy hxy =>
      (robust_known (A := prodAdm A₁ A₂) (V := tri V₁ V₂) (y, ⊤) ⟨hy, h₂⟩
        (prod_le_iff.2 ⟨hxy, le_top _⟩)).1)
    (Robust.le_known (A := prodAdm A₁ A₂) (V := tri V₁ V₂) (x := (known A₁ V₁, ⊥))
      fun y hy hxy => prod_le_iff.2 ⟨robust_known y.1 hy.1 hxy.1, bot_le _⟩).1

/-- The second component of what is known for a triangular validity is known at the knowledge
of the first component: the stratified knowledge contains the flat one. -/
theorem known_tri_snd_le (h₁ : A₁ (known A₁ V₁)) :
    (known (prodAdm A₁ A₂) (tri V₁ V₂)).2 ≤ known A₂ (V₂ (known A₁ V₁)) :=
  Robust.le_known fun y hy hxy =>
    (robust_known (A := prodAdm A₁ A₂) (V := tri V₁ V₂) (known A₁ V₁, y) ⟨h₁, hy⟩
      (prod_le_iff.2 ⟨(Robust.le_known fun y' hy' hxy' =>
          (robust_known (A := prodAdm A₁ A₂) (V := tri V₁ V₂) (y', y) ⟨hy', hy⟩
            (prod_le_iff.2 ⟨hxy', hxy⟩)).1), hxy⟩)).2

/-- The stratified knowledge is consistent for the triangular validity. -/
theorem tri_consistent (h₁ : A₁ (known A₁ V₁)) (h₂ : A₂ (known A₂ (V₂ (known A₁ V₁)))) :
    Consistent (tri V₁ V₂) (known A₁ V₁, known A₂ (V₂ (known A₁ V₁))) :=
  ⟨known_consistent h₁, known_consistent h₂⟩

/-- The stratified knowledge can be strictly above the flat one: on `Prop × Prop` with the first
component never valid and the second valid when the first is not known, the flat knowledge has
the second component `False` (some knowledge above knows the first) and the stratified one has
`True`. -/
theorem exists_known_tri_snd_ne :
    ∃ (V₁ : Prop → Prop) (V₂ : Prop → Prop → Prop),
      (known (prodAdm (fun _ => True) fun _ => True) (tri V₁ V₂)).2 ≠
        known (fun _ => True) (V₂ (known (fun _ => True) V₁)) := by
  refine ⟨fun _ => False, fun y₁ _ => ¬y₁, fun h => ?_⟩
  have h₁ : known (fun _ : Prop => True) (fun _ => False) = False := known_const False
  have h₂ : known (fun _ : Prop => True) (fun _ : Prop => ¬False) = (¬False) := known_const _
  rw [h₁, h₂] at h
  have hk := (robust_known (A := prodAdm (fun _ : Prop => True) fun _ : Prop => True)
    (V := tri (fun _ : Prop => False) fun y₁ _ => ¬y₁) (True, True) ⟨trivial, trivial⟩
    (prod_le_iff.2 ⟨fun _ => trivial, fun _ => trivial⟩)).2
  exact hk (h ▸ not_false) trivial

/-- With the generated knowledges the comparison `known_tri_snd_le` fails: what is known for the
product is found through approximations of the first component, where the stratified knowledge
sees the first component only as it is in the end, and the product may know more. Both are
consistent. On `Prop × (Bool → Prop)` let `V₁` be `False` and let `V₂ y₁ z` hold of `true` when
`y₁` holds or `false` is not in `z`. The knowledges that the product generates are `(True, ⊤)`
and `(False, {true})`, so `true` is known in the second component. Stratified, the first
component is `False` and `V₂ False ⊤` is empty. -/
theorem exists_known_generated_tri_snd_not_le :
    ∃ (V₁ : Prop → Prop) (V₂ : Prop → (Bool → Prop) → Bool → Prop),
      ¬(known (Generated (tri V₁ V₂)) (tri V₁ V₂)).2 ≤
        known (Generated (V₂ (known (Generated V₁) V₁))) (V₂ (known (Generated V₁) V₁)) := by
  refine ⟨fun _ => False, fun y₁ z b => b = true ∧ (y₁ ∨ ¬z false), fun h => ?_⟩
  have hflat := (generated_known
    (V := tri (fun _ : Prop => False) fun y₁ (z : Bool → Prop) b => b = true ∧ (y₁ ∨ ¬z false))).mem
    (A := fun p => p.2 true ∧ (p.2 false → p.1))
    (fun s hs => ⟨set_sInf_iff.2 fun _ ⟨p, hp, e⟩ => e ▸ (hs p hp).1,
      fun hf _ ⟨p, hp, e⟩ => e ▸ (hs p hp).2 (set_sInf_iff.1 hf p.2 ⟨p, hp, rfl⟩)⟩)
    (fun y hy => ⟨⟨rfl, (Classical.em (y.2 false)).imp hy.2 id⟩,
      fun hf => Bool.noConfusion hf.1⟩)
  have h₁ : ¬known (Generated fun _ : Prop => False) (fun _ => False) :=
    known_generated_consistent (V := fun _ : Prop => False)
  have htop : Generated (fun (z : Bool → Prop) b => b = true ∧
      (known (Generated fun _ : Prop => False) (fun _ => False) ∨ ¬z false)) ⊤ :=
    .sInf (s := fun _ => False) fun _ h => h.elim
  exact (htop.known_le_apply true (h true hflat.1)).2.elim h₁
    fun hn => hn (set_top_iff.2 trivial)

/-- With the generated knowledges the stratified knowledge may also know more than the product
(the example of `exists_known_tri_snd_ne`): the two are not comparable in general. -/
theorem exists_known_generated_tri_snd_not_ge :
    ∃ (V₁ : Prop → Prop) (V₂ : Prop → Prop → Prop),
      ¬known (Generated (V₂ (known (Generated V₁) V₁))) (V₂ (known (Generated V₁) V₁)) ≤
        (known (Generated (tri V₁ V₂)) (tri V₁ V₂)).2 := by
  refine ⟨fun _ => False, fun y₁ _ => ¬y₁, fun h => ?_⟩
  have h₁ : ¬known (Generated fun _ : Prop => False) (fun _ => False) :=
    known_generated_consistent (V := fun _ : Prop => False)
  have h₂ : known
      (Generated fun _ : Prop => ¬known (Generated fun _ : Prop => False) (fun _ => False))
      (fun _ : Prop => ¬known (Generated fun _ : Prop => False) (fun _ => False)) :=
    le_known (z := True) (fun _ _ _ => h₁) trivial
  have htop : Generated (tri (fun _ : Prop => False) fun y₁ (_ : Prop) => ¬y₁) ⊤ :=
    .sInf (s := fun _ => False) fun _ h => h.elim
  exact htop.known_le_apply.2 (h h₂) fun _ ⟨_, hf, _⟩ => hf.elim

end Triangular

section Stratified
variable {I : Type _} {lt : I → I → Prop} {C : I → Type _} [∀ r, CompleteLattice (C r)]

/-- The *stratified knowledge* along a well-founded order: at each rank `r`, what is known for
the validity of rank `r` taken at the stratified knowledge of the ranks below `r`. A rank
mentions the ranks below it exactly and itself robustly. -/
noncomputable def knownStrat (hwf : WellFounded lt)
    (A : ∀ r, (∀ s, lt s r → C s) → C r → Prop)
    (V : ∀ r, (∀ s, lt s r → C s) → C r → C r) : ∀ r, C r :=
  hwf.fix fun r below => known (A r below) (V r below)

variable {hwf : WellFounded lt} {A : ∀ r, (∀ s, lt s r → C s) → C r → Prop}
  {V : ∀ r, (∀ s, lt s r → C s) → C r → C r}

/-- The stratified knowledge of rank `r` is what is known at the stratified knowledge below
`r`. -/
theorem knownStrat_eq (r : I) :
    knownStrat hwf A V r =
      known (A r fun s _ => knownStrat hwf A V s) (V r fun s _ => knownStrat hwf A V s) :=
  hwf.fix_eq _ r

/-- The stratified knowledge is consistent at every rank at which it is admissible. -/
theorem knownStrat_consistent (r : I)
    (h : A r (fun s _ => knownStrat hwf A V s) (knownStrat hwf A V r)) :
    knownStrat hwf A V r ≤ V r (fun s _ => knownStrat hwf A V s) (knownStrat hwf A V r) := by
  have e := knownStrat_eq (hwf := hwf) (A := A) (V := V) r
  rw [e] at h ⊢
  exact known_consistent h

/-- With the generated knowledges at every rank, the stratified knowledge is consistent at every
rank, with no hypothesis. -/
theorem knownStrat_generated_consistent (r : I) :
    knownStrat hwf (fun r below => Generated (V r below)) V r ≤
      V r (fun s _ => knownStrat hwf (fun r below => Generated (V r below)) V s)
        (knownStrat hwf (fun r below => Generated (V r below)) V r) :=
  knownStrat_consistent r (by rw [knownStrat_eq]; exact generated_known)

/-- If no rank mentions itself, the stratified knowledge solves the recursion on the rank. -/
theorem knownStrat_eq_of_const {V₀ : ∀ r, (∀ s, lt s r → C s) → C r} (r : I) :
    knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) r =
      V₀ r fun s _ => knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) s := by
  rw [knownStrat_eq, known_const]

/-- If no rank mentions itself, the stratified knowledge is the only solution of the recursion
on the rank. -/
theorem eq_knownStrat_of_const {V₀ : ∀ r, (∀ s, lt s r → C s) → C r} {K : ∀ r, C r}
    (h : ∀ r, K r = V₀ r fun s _ => K s) (r : I) :
    K r = knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) r := by
  induction r using hwf.induction with
  | _ r ih =>
    rw [h r, knownStrat_eq_of_const]
    exact congrArg (V₀ r) (funext fun s => funext fun hs => ih s hs)

end Stratified

/-! ## Closing -/

section Closing
variable {L P : Type _} [CompleteLattice L] [CompleteLattice P]

/-- **Coinductive closing.** `F` is the step of a judgment with extra moves and `F₀` the plain
step, and both judgments are taken up to a closure `clo` (`gpaco`,
`NoStepIndex/Fixpoint/GPaco.lean`). If one step of `F` from the judgment of `F` is a judgment of
`F₀` under every guarded hypothesis that contains the judgment of `F`, then the judgment of `F`
is a judgment of `F₀`. It is simulation at the identity (`gpaco_bot_sim`). Under a change of
world, a left adjoint in place of the identity, it is the linking theorem of the program logic
(`pwp_bot_sim`, `pwp_link`), where the hypothesis is what an implementation of an interface
proves. -/
theorem gpaco_bot_le_gpaco_bot_of_apply_le {F F₀ clo : P → P} (hF : Monotone F)
    (hF₀ : Monotone F₀) (hclo : Monotone clo)
    (h : ∀ g, gpaco F clo ⊥ ⊥ ≤ g → F (gpaco F clo ⊥ ⊥) ≤ gpaco F₀ clo ⊥ g) :
    gpaco F clo ⊥ ⊥ ≤ gpaco F₀ clo ⊥ ⊥ :=
  gpaco_bot_sim (ρ := id) (ρ' := id) hF hF₀ hclo (fun _ _ => Iff.rfl) (fun _ => le_refl _)
    fun g _ hg => h g hg

/-- The plain case of the coinductive closing: no closure, and at the judgment `gfp F` every
step of `F` is one step of `F₀`. -/
theorem gfp_le_gfp_of_apply_le {F F₀ : P → P} (hF : Monotone F)
    (h : F (gfp F) ≤ F₀ (gfp F)) : gfp F ≤ gfp F₀ :=
  gfp_coind (le_trans (gfp_unfold_le hF) h)

/-- **A consistent knowledge is sound.** For a knowledge `x` let `St x` be the step of the
judgment relative to `x` (the plain step and the moves that `x` licenses), `St₀ x` the plain
step, `clo x` their closure, and `val x w` the knowledge of the claims whose bodies take a plain
step into the family `w`; the validity is `val y` at the judgment relative to `y`. The *licence
law* says that if every claim of `x` takes a plain step into the relative judgment, then one
step of the relative judgment from itself is a plain judgment under every guarded hypothesis
that contains the relative judgment. Then the relative judgment of a consistent `x` is a plain
judgment, and every claim of `x` takes a plain step into the plain judgment. (In the program
logic the licence law of a knowledge of claims is `Claims.Consistent.wpStep_iface`, and the
conclusion is `Claims.Consistent.pwp_close`, an instance of this theorem.) -/
theorem Consistent.sound {St St₀ clo : L → P → P} {val : L → P → L} {x : L}
    (hSt : Monotone (St x)) (hSt₀ : Monotone (St₀ x)) (hclo : Monotone (clo x))
    (hval : Monotone (val x))
    (hlic : x ≤ val x (gpaco (St x) (clo x) ⊥ ⊥) → ∀ g, gpaco (St x) (clo x) ⊥ ⊥ ≤ g →
      St x (gpaco (St x) (clo x) ⊥ ⊥) ≤ gpaco (St₀ x) (clo x) ⊥ g)
    (hx : Consistent (fun y => val y (gpaco (St y) (clo y) ⊥ ⊥)) x) :
    gpaco (St x) (clo x) ⊥ ⊥ ≤ gpaco (St₀ x) (clo x) ⊥ ⊥ ∧
      x ≤ val x (gpaco (St₀ x) (clo x) ⊥ ⊥) :=
  have h := gpaco_bot_le_gpaco_bot_of_apply_le hSt hSt₀ hclo (hlic hx)
  ⟨h, le_trans hx (hval h)⟩

variable {C M : Type _} [CompleteLattice M]

/-- `x` under the hypothesis `φ`:`x` if `φ` holds, and `⊤` otherwise. -/
def guard (φ : Prop) (x : M) : M := sInf fun z => φ ∧ z = x

theorem guard_le {φ : Prop} (h : φ) (x : M) : guard φ x ≤ x := sInf_le ⟨h, rfl⟩

theorem le_guard {φ : Prop} {x z : M} (h : φ → z ≤ x) : z ≤ guard φ x :=
  le_sInf fun _ ⟨hφ, e⟩ => e ▸ h hφ

/-- The *measured* validity for a judgment `T` (the judgment `T y c` of the claim `c` in the
world of the knowledge `y`) and an order on the claims: the claim `c` is valid at `y` when its
judgment holds under the hypothesis that the claims of `y` below `c` entail theirs. -/
def measured (lt : C → C → Prop) (T : (C → M) → C → M) (y : C → M) (c : C) : M :=
  guard (∀ c', lt c' c → y c' ≤ T y c') (T y c)

/-- Inductive closing: along a well-founded order, a knowledge that is consistent for the
measured validity entails the judgment. No law of `T` is used. -/
theorem le_of_le_measured {lt : C → C → Prop} (hwf : WellFounded lt) {T : (C → M) → C → M}
    {y : C → M} (h : Consistent (measured lt T) y) : y ≤ T y := fun c => by
  induction c using hwf.induction with
  | _ c ih => exact le_trans (h c) (guard_le ih _)

end Closing

end Lattice
end NoStepIndex

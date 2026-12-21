import CallStudy.Tail

/-! A typed handoff at the crossing after the machine has saved, restored
and rehomed the data. I contains the context index, M the saved image and H
the complete restoration choice, including the hart and register file. -/

noncomputable section
namespace NoStepIndex.CallStudy.Switch
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {I M H : Type _}

/-- Keep the machine-specific assertions abstract. The park token is indexed by
the receiver and the suspended peer. The payload may restrict either branch. -/
structure Convention (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)]
    (I M H : Type _) where
  good : I → M → Prop
  cells : I → M → iProp B GF
  stack : I → M → iProp B GF
  admissible : I → M → H → Prop
  restored : I → M → H → iProp B GF
  park : I → I → iProp B GF
  raw : I → I → iProp B GF
  payload : I → H → I → Bool → iProp B GF

variable (S : Convention B GF I M H)
  {G : I × M × H → iProp B GF} {R : I → iProp B GF} {i j : I} {m : M} {h : H}

/-- One linear continuation, instantiable at an admissible future restoration. -/
abbrev ticket (G : I × M × H → iProp B GF) (i : I) (m : M) : iProp B GF :=
  iprop(∀ h, ⌜S.admissible i m h⌝ -∗ G (i, m, h))

abbrev record (G : I × M × H → iProp B GF) (i : I) : iProp B GF :=
  iprop(∃ m, ⌜S.good i m⌝ ∗ S.cells i m ∗ S.stack i m ∗ ticket S G i m)

abbrev offer (R : I → iProp B GF) (i j : I) (back : Bool) : iProp B GF :=
  if back then iprop(S.park i j ∗ R j) else S.raw i j

/-- Restored machine context and PC, its own cells, the outgoing party, and payload.
The stack has already passed into the restored context. -/
abbrev input (R : I → iProp B GF) (q : I × M × H) : iProp B GF :=
  iprop(S.restored q.1 q.2.1 q.2.2 ∗ S.cells q.1 q.2.1 ∗
    ∃ j back, offer S R q.1 j back ∗ S.payload q.1 q.2.2 j back)

theorem pack (ok : S.good i m) :
    S.cells i m ∗ S.stack i m ∗ ticket S G i m ⊢ record S G i := by
  iintro ⟨Ha, Hb, Hk⟩
  iexists m
  iframe Ha Hb Hk
  ipureintro
  exact ok

/-- This premise is exactly where a port must supply the register, stack and
context-authority proof. It need not duplicate the continuation. -/
abbrev transferred (i : I) (m : M) (h : H) (j : I) (back : Bool)
    (R : I → iProp B GF) : iProp B GF :=
  iprop(S.restored i m h ∗ S.cells i m ∗ offer S R i j back ∗ S.payload i h j back)

theorem handoff {back : Bool} {Q : iProp B GF} (ok : S.admissible i m h)
    (use : G (i, m, h) ∗ input S R (i, m, h) ⊢ Q) :
    ticket S G i m ∗ transferred S i m h j back R ⊢ Q := by
  iintro ⟨Hk, Hctx, Hcells, Ho, Hp⟩
  iapply use
  isplitl [Hk]
  · iapply Hk $$ %h %ok
  · isplitl [Hctx]
    · iexact Hctx
    isplitl [Hcells]
    · iexact Hcells
    iexists j, back
    iframe Ho Hp

theorem park_caller (T : Convention B GF I M H) (ok : T.good j m) :
    S.park i j ∗ T.cells j m ∗ T.stack j m ∗ ticket T G j m ⊢
      offer S (record T G) i j true :=
  sep_mono_right (pack T ok)

theorem leave (R : I → iProp B GF) :
    S.raw i j ⊢ offer S R i j false := .rfl

variable {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs : Type _} [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  {β : Bound Ordinal.{0}}
  (decode : (I × M × H → iProp B GF) → Label Ordinal.{0} B GF U → iProp B GF)
  (loop : H → Expr)

/-- Each restoration instance is a claim about the nonreturning hart. Its
precondition contains the peer's suspended continuation. -/
abbrev chain : Claims B GF U Expr Empty (I × M × H) where
  dec := decode
  mask _ := ⊤
  expr q := loop q.2.2
  pre G := input S (record S G)
  post _ _ w := nomatch w

omit [InvIn GF U] [ProgramG B GF State Empty] in
theorem never_value (e : Expr) : toVal e = none := by
  cases h : toVal e with
  | none => rfl
  | some w => exact nomatch w

/-- First route, at the point after a real guard. -/
theorem resume_direct {back : Bool} (ok : S.admissible i m h) :
    ticket S G i m ∗ transferred S i m h j back (record S G) ⊢
      resumeWP (chain S decode loop) β G ⊤ (loop h) (fun w => nomatch w) :=
  handoff S ok (resume (chain S decode loop) (c := (i, m, h)) (never_value _))

/-- Second route, in the relative WP. -/
theorem resume_licence {back : Bool} (ok : S.admissible i m h) :
    ticket S G i m ∗ transferred S i m h j back (record S G) ⊢
      pwp β (decode G) ((chain S decode loop).relative ∅ G) ⊥ ⊤ (loop h)
        (fun w => nomatch w) :=
  handoff S ok ((chain S decode loop).gwp_run_post (c := (i, m, h))
    CallSpec.le_union_left subset_refl (never_value _))

abbrev certified (β : Bound Ordinal.{0}) := (chain S decode loop).known β ∅

/-- At the closed knowledge we get the actual hart WP. -/
theorem resume_final {back : Bool} (ok : S.admissible i m h) :
    ticket S (certified S decode loop β) i m ∗
      transferred S i m h j back (record S (certified S decode loop β)) ⊢
        pwp β (decode (certified S decode loop β)) ∅ ⊥ ⊤ (loop h) (fun w => nomatch w) :=
  handoff S ok <| (sep_mono_left (Claims.known_plain (A := chain S decode loop)
    (c := (i, m, h)))).trans wand_elim_left

/-- Exact producer obligation. The private resource is fixed before the hart
and proposed knowledge are chosen. One implementation must work at each of them. -/
theorem deposit_iff {P : iProp B GF} :
    (P ⊢ ticket S (certified S decode loop β) i m) ↔
      ∀ G, (chain S decode loop).Generated β ∅ G → ∀ h, S.admissible i m h →
        P ⊢ direct (chain S decode loop) β G (i, m, h) := by
  simp only [empty_valid]
  constructor
  · intro carry G gen h ok
    refine Entails.trans ?_ (gen.known_le_apply (i, m, h))
    unfold certified Claims.known at carry
    iintro HP
    ihave H := carry $$ HP
    iapply H $$ %h %ok
  · intro impl
    iintro HP %h %ok
    have good : P ⊢ certified S decode loop β (i, m, h) :=
      Claims.known_intro fun G gen => impl G gen h ok
    iapply good $$ HP

theorem redeem :
    ticket S (certified S decode loop β) i m ⊢
      ticket S ((chain S decode loop).plain β ∅ (certified S decode loop β)) i m :=
  forall_mono fun _ => wand_mono_right Claims.known_plain

/-- The exact constraint for accepting an opaque final-world wand as a ticket. -/
theorem opaque_iff :
    (ticket S ((chain S decode loop).plain β ∅ (certified S decode loop β)) i m ⊢
      ticket S (certified S decode loop β) i m) ↔
    ∀ G, (chain S decode loop).Generated β ∅ G → ∀ h, S.admissible i m h →
      ticket S ((chain S decode loop).plain β ∅ (certified S decode loop β)) i m ⊢
        (chain S decode loop).valid β ∅ G (i, m, h) := by
  rw [deposit_iff, empty_valid]

end NoStepIndex.CallStudy.Switch

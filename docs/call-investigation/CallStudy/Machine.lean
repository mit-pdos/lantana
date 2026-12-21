import CallStudy.Switch
import NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask

/-! A miniature hart language. The two steps delimit a window during which
a suspended process is kept in an invariant. A hart mismatch is stuck. -/

noncomputable section
namespace NoStepIndex.CallStudy.Machine
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc)
open HeapLangNotation Ordinals Switch
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask
  (CellU Base CellGF WProp cellInv cellInv_acc)

inductive Party where
  | proc
  | sched (hart : Bool)
open Party

abbrev Resume := Party × Bool × Bool
abbrev Index := Party × Unit × Resume

def peer : Party → Bool → Party
  | proc, h => sched h
  | sched _, _ => proc

def allowed : Party → Bool → Prop
  | proc, _ => True
  | sched k, h => k = h

theorem opposite (i : Party) (h : Bool) : allowed (peer i h) h := by
  cases i <;> simp [peer, allowed]

theorem back_to {i : Party} {h : Bool} (ok : allowed i h) : peer (peer i h) h = i := by
  cases i <;> simp [peer, allowed] at *
  exact ok.symm

inductive Code where
  | start (a : Resume)
  | midway (a : Resume)
  | idle (h : Bool)
  | retire (h : Bool)
  | migrate (target : Bool)
open Code

def next (a : Resume) := if a.2.2 then start (peer a.1 a.2.1, a.2.1, true) else idle a.2.1

inductive Step : Code × Bool → List Unit → Code × Bool × List Code → Prop where
  | first (a : Resume) : Step (start a, a.2.1) [] (midway a, a.2.1, [])
  | second (a : Resume) : Step (midway a, a.2.1) [] (next a, a.2.1, [])
  | spin (h b) : Step (idle h, b) [] (idle h, b, [])
  | finish (h) : Step (retire h, h) [] (start (sched h, h, false), h, [])
  | move (h) : Step (migrate h, !h) [] (start (proc, h, true), h, [])

instance : Language Code Bool Unit Empty where
  primStep := Step
  toVal _ := none
  ofVal w := nomatch w
  coe_of_toVal_eq_some := by intros; contradiction
  toVal_coe w := nomatch w
  val_stuck _ := rfl

theorem spin_step (h : Bool) : idle h -ᵖ-> idle h where
  safe b := ⟨_, _, _, Step.spin h b⟩
  deterministic k := by cases k; exact ⟨rfl, rfl, rfl, rfl⟩

abbrev rank : Ordinal.{0} := Rank.succ Rank.zero
abbrev bound : Bound Ordinal.{0} := .rank rank
abbrev post : Empty → WProp := fun w => nomatch w

/-- Distinct full fragments stand for saved cells, stack, parking permission
and a private resource captured in each linear continuation. -/
def loc (i : Party) (n : Int) : Loc := match i with
  | proc => ⟨n⟩
  | sched false => ⟨n+4⟩
  | sched true => ⟨n+8⟩

abbrev ownAt (l : Loc) : WProp := iprop(l ↦ hl_val(#()))
abbrev cells (i : Party) := ownAt (loc i 1)
abbrev stack (i : Party) := ownAt (loc i 2)
abbrev auth (i : Party) := ownAt (loc i 3)
abbrev saved (i : Party) := ownAt (loc i 4)
abbrev free := ownAt ⟨0⟩
abbrev handle := cellInv ⊤ Rank.zero ⟨0⟩

abbrev key (h : Bool) : Loc := if h then ⟨14⟩ else ⟨13⟩
abbrev active (h : Bool) := ownAt (key h)

scoped instance : ProgramG Base CellGF Bool Empty where
  stateInterp h := active (!h)
  forkPost w := nomatch w

abbrev S : Convention Base CellGF Party Unit Resume where
  good _ _ := True
  cells i _ := cells i
  stack i _ := stack i
  admissible i _ a := a.1 = i ∧ allowed i a.2.1
  restored i _ _ := iprop(stack i ∗ auth i)
  park _ j := auth j
  raw _ j := cells j
  payload i a j b := iprop(⌜j = peer i a.2.1 ∧ b = a.2.2⌝ ∗ handle ∗ active a.2.1)

abbrev interp (G : Index → WProp) : (s : Ordinal.{0}) → LabelAt Base CellGF CellU s → WProp
  | _, .cell _ => iprop(free ∨ record S G proc)

abbrev decode (G : Index → WProp) := dec (interp G)
abbrev jobs := chain S decode start
abbrev K := certified S decode start bound

theorem exclusive (l : Loc) : ownAt l ∗ ownAt l ⊢ False := by
  refine pointsTo_ne.trans ?_
  iintro %h
  exact (h rfl).elim

variable {G : Index → WProp}

theorem fits_record (hg : FitsAll rank G) (i : Party) : Fits rank (record S G i) :=
  Fits.exists fun _ => (fits_true _).sep <| (fits_pointsTo _ _ _).sep <|
    (fits_pointsTo _ _ _).sep <| Fits.forall fun _ => (fits_pure _ _).wand (hg _)

theorem ranked : jobs.AtRank rank where
  decBelow G h := DecBelow.dec_of_fits (D := interp G) fun _ x _ => by
    cases x with
    | cell => exact (fits_pointsTo _ _ _).or (fits_record h _)
  fits_pre G hg q := by
    refine ((fits_pointsTo _ _ _).sep (fits_pointsTo _ _ _)).sep <|
      (fits_pointsTo _ _ _).sep <| Fits.exists fun j => Fits.exists fun back =>
      Fits.sep ?_ ((fits_pure _ _).sep ((fits_invAt (Rank.lt_succ _)).sep (fits_pointsTo _ _ _)))
    cases back
    · exact fits_pointsTo _ _ _
    · exact (fits_pointsTo _ _ _).sep (fits_record hg _)
  fits_post _ _ _ w := nomatch w
  fits_stateInterp _ := fits_pointsTo _ _ _
  fits_forkPost w := nomatch w

theorem storable : Storable (interp K) Rank.zero iprop(free ∨ record S K proc) ∧
    Fits rank iprop(free ∨ record S K proc) :=
  ⟨⟨.cell ⟨0⟩, rfl⟩, (fits_pointsTo _ _ _).or (fits_record ranked.fits_known _)⟩

abbrev waiting (G : Index → WProp) : Party → WProp
  | proc => free
  | sched k => record S G (sched k)

theorem one_record : record S G proc ⊢ cells proc := by
  iintro ⟨%m, -, H, -⟩
  iexact H

/-- Exchange the entire continuation for the empty-slot token. A scheduler
continuation stays local. -/
theorem put (i : Party) :
    handle ∗ record S G i ⊢ fupd bound (decode G) ⊤ ⊤ (waiting G i) := by
  cases i with
  | sched => exact sep_elim_right.trans fupd_intro
  | proc =>
    iintro ⟨#I, Hr⟩
    imod cellInv_acc (D := interp G) subset_refl $$ I with ⟨(He | Hd), Hclose⟩
    · imod Hclose $$ [Hr]
      · iright
        iexact Hr
      imodintro
      iexact He
    · ihave H1 := one_record $$ Hr
      ihave H2 := one_record $$ Hd
      iapply false_elim
      iapply exclusive $$ [$H1 $H2]

theorem get (i : Party) :
    handle ∗ waiting G i ⊢ fupd bound (decode G) ⊤ ⊤ (record S G i) := by
  cases i with
  | sched => exact sep_elim_right.trans fupd_intro
  | proc =>
    iintro ⟨#I, He⟩
    imod cellInv_acc (D := interp G) subset_refl $$ I with ⟨(Hf | Hr), Hclose⟩
    · iapply false_elim
      iapply exclusive $$ [$He $Hf]
    · imod Hclose $$ [He]
      · ileft
        iexact He
      imodintro
      iexact Hr

abbrev evidence (q : Index) : WProp :=
  iprop(⌜S.admissible q.1 q.2.1 q.2.2⌝ ∗ saved q.1)

theorem save (ih : evidence ≤ G) (i : Party) :
    saved i ⊢ ticket S G i () := by
  iintro H %a %ok
  iapply ih (i, (), a)
  isplitl []
  · ipureintro
    exact ok
  · iexact H

theorem pinned (h : Bool) : ¬ S.admissible (sched h) () (sched h, !h, true) := by
  cases h <;> simp [allowed]

theorem migratable (h : Bool) : S.admissible proc () (proc, h, true) := ⟨rfl, trivial⟩

theorem rotate (h k : Bool) :
    active h ∗ active (!h) ⊢ active (!k) ∗ active k := by
  cases h <;> cases k <;> first | exact .rfl | exact sep_comm.1

theorem unique {x y z : Code} {h k j : Bool} {obs es}
    (s : Step (x, h) [] (y, k, [])) (t : Step (x, h) obs (z, j, es)) :
    y = z ∧ k = j ∧ es = [] := by
  cases s <;> cases t <;> exact ⟨rfl, rfl, rfl⟩

/-- The state holds the other hart's fragment. A step needs the active
hart, and hands over the new active fragment when the state changes. -/
theorem physical_step {x y : Code} {h k : Bool} {W : Conf Base CellGF Code Empty → WProp}
    (step : Step (x, h) [] (y, k, [])) :
    active h ∗ (active k -∗ W (⊤, y, post)) ⊢ wpPre bound (decode G) W (⊤, x, post) := by
  rw [wpPre_of_toVal_none (e := x) rfl]
  iintro ⟨H, Hk⟩ %b Hσ
  have defn : stateInterp (B := Base) (GF := CellGF) (Val := Empty) b = active (!b) := rfl
  rw [defn]
  by_cases ok : b = h
  · subst b
    imod fupd_mask_subset (β := bound) (d := decode G) empty_subset with Hclose
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, step⟩
    iintro %obs %z %j %es %s
    obtain ⟨rfl, rfl, rfl⟩ := unique step s
    imod Hclose
    imodintro
    icases rotate h k $$ [$H $Hσ] with ⟨Hσ, H⟩
    isplitl [Hσ]
    · exact .rfl
    isplitl [H Hk]
    · iapply Hk $$ H
    · iempintro
  · have e : (!b) = h := by cases b <;> cases h <;> first | rfl | contradiction
    rw [e]
    iapply false_elim
    iapply exclusive (key h) $$ [$H $Hσ]

theorem take_step {J : CallSpec Base CellGF Code Empty} {x y : Code} {h k : Bool}
    {X Y : Conf Base CellGF Code Empty → WProp} (step : Step (x, h) [] (y, k, [])) :
    active h ∗ (active k -∗ gwp bound (decode G) J Y Y ⊤ y post) ⊢
      gwp bound (decode G) J X Y ⊤ x post :=
  (physical_step step).trans wpPre_gwp

/-- The part common to both proof methods. The first physical step guards
the hypotheses. A second separates the deposit from the withdrawal. -/
theorem round {J : CallSpec Base CellGF Code Empty}
    {X : Conf Base CellGF Code Empty → WProp} (ih : evidence ≤ G)
    (runNext : ∀ i m a j, S.admissible i m a → ticket S G i m ∗
      transferred S i m a j true (record S G) ⊢ gwp bound (decode G) J X X ⊤ (start a) post)
    (q : Index) :
    evidence q ∗ input S (record S G) q ⊢
      wpPre bound (decode G) (gwpConf bound (decode G) J X X) (⊤, start q.2.2, post) := by
  rcases q with ⟨i, ⟨⟩, t, h, b⟩
  iintro ⟨⟨%had, Hs⟩, ⟨Hst, Ha⟩, Hc, %j, %back, Ho, %hp, #I, Hz⟩
  change t = i ∧ allowed i h at had
  obtain ⟨rfl, ok⟩ := had
  change j = peer t h ∧ back = b at hp
  obtain ⟨rfl, rfl⟩ := hp
  iapply physical_step (G := G) (Step.first (t, h, back))
  isplitl [Hz]
  · iexact Hz
  iintro Hz
  cases back
  · iapply take_step (Step.second (t, h, false))
    isplitl [Hz]
    · iexact Hz
    iintro -
    simp only [next, Bool.false_eq_true, ↓reduceIte]
    iapply gwp_of_pure_step_self (spin_step h)
  · simp only [offer, ↓reduceIte]
    icases Ho with ⟨Ht, Hr⟩
    imod put (peer t h) (G := G) $$ [$I $Hr] with Hw
    iapply take_step (Step.second (t, h, true))
    isplitl [Hz]
    · iexact Hz
    iintro Hz
    simp only [next, ↓reduceIte]
    imod get (peer t h) (G := G) $$ [$I $Hw] with ⟨%m, -, Hc', Hst', Hk⟩
    ihave Hown := save ih t $$ Hs
    ihave Ho := park_caller S S (i := peer t h) (j := t) (m := ()) (G := G)
        trivial $$ [$Ha $Hc $Hst $Hown]
    iapply runNext (peer t h) m (peer t h, h, true) t ⟨rfl, opposite t h⟩
    isplitl [Hk]
    · iexact Hk
    isplitl [Hst' Ht]
    · isplitl [Hst']
      · iexact Hst'
      · iexact Ht
    isplitl [Hc']
    · iexact Hc'
    isplitl [Ho]
    · iexact Ho
    isplit
    · ipureintro
      exact ⟨(back_to ok).symm, rfl⟩
    · isplitl []
      · iexact I
      · iexact Hz

theorem via_hypotheses : evidence ≤ K := by
  unfold K certified
  rw [← empty_known]
  refine Lattice.known_coind fun G _ ih q => ?_
  unfold direct
  rw [physical_eq]
  exact wand_intro <| round (J := ∅) (X := obligations jobs G) ih
    (fun _ _ _ _ ad => resume_direct S decode start ad) q

theorem via_licence : evidence ≤ K := by
  refine Lattice.known_coind fun G _ ih q => ?_
  rw [Claims.valid_eq, empty_step]
  exact wand_intro <| round (J := jobs.relative ∅ G) (X := ⊥) ih
    (fun _ _ _ _ ad => resume_licence S decode start ad) q

/-- The resources for two parties on one hart, ready before allocation. -/
abbrev bundle (i : Party) : WProp := iprop(cells i ∗ stack i ∗ auth i ∗ saved i)
abbrev boot (b h : Bool) : WProp := iprop(active b ∗ free ∗ bundle proc ∗ bundle (sched h))
abbrev hartWP (e : Code) := pwp bound (decode K) ∅ ⊥ ⊤ e post

theorem allocate : free ⊢ fupd bound (decode K) ⊤ ⊤ handle := by
  iintro He
  iapply invAt_alloc (CellU.cell ⟨0⟩) ⊤
  ileft
  iexact He

theorem restore (proof : evidence ≤ K) (h : Bool) :
    active h ∗ handle ∗ auth proc ∗ record S K proc ∗ bundle (sched h) ⊢
      hartWP (start (proc, h, true)) := by
  iintro ⟨Hz, #I, Ha, ⟨%m, -, Hc, Ht, Hk⟩, Hc', Ht', Ha', Hs'⟩
  cases m
  ihave Hk' := save proof (sched h) $$ Hs'
  ihave Ho := park_caller S S (i := proc) (j := sched h) (m := ()) (G := K)
    trivial $$ [$Ha' $Hc' $Ht' $Hk']
  iapply resume_final S decode start (i := proc) (j := sched h) (back := true)
    (m := ()) (migratable h)
  isplitl [Hk]
  · iexact Hk
  isplitl [Ht Ha]
  · isplitl [Ht]
    · iexact Ht
    · iexact Ha
  isplitl [Hc]
  · iexact Hc
  isplitl [Ho]
  · iexact Ho
  isplit
  · ipureintro
    exact ⟨rfl, rfl⟩
  · isplitl []
    · iexact I
    · iexact Hz

theorem prepare (proof : evidence ≤ K) (b h : Bool) :
    boot b h ⊢ fupd bound (decode K) ⊤ ⊤
      iprop(active b ∗ handle ∗ auth proc ∗ record S K proc ∗ bundle (sched h)) := by
  iintro ⟨Hz, He, ⟨Hc, Ht, Ha, Hs⟩, Hsched⟩
  imod allocate $$ He with #I
  ihave Hk := save proof proc $$ Hs
  ihave Hr := pack S (G := K) (i := proc) (m := ()) trivial $$ [$Hc $Ht $Hk]
  imodintro
  iframe Hz I Ha Hr Hsched

theorem dispatch (proof : evidence ≤ K) (h : Bool) :
    boot h h ⊢ hartWP (start (proc, h, true)) :=
  (prepare proof h h).trans ((fupd_mono (restore proof h)).trans fupd_gwp)

/-- Park the process while running on the other hart. The original stack,
private continuation and cells are in the invariant at the migration step. -/
theorem migrate_process (proof : evidence ≤ K) (h : Bool) :
    boot (!h) h ⊢ hartWP (migrate h) := by
  iintro Hb
  imod prepare proof (!h) h $$ Hb with ⟨Hz, #I, Ha, Hr, Hsched⟩
  imod put proc (G := K) $$ [$I $Hr] with Hw
  iapply take_step (G := K) (Step.move h)
  isplitl [Hz]
  · iexact Hz
  iintro Hz
  imod get proc (G := K) $$ [$I $Hw] with Hr
  iapply restore proof h
  iframe Hz I Ha Hr Hsched

theorem zombie (proof : evidence ≤ K) (h : Bool) :
    active h ∗ free ∗ cells proc ∗ bundle (sched h) ⊢ hartWP (retire h) := by
  iintro ⟨Hz, He, Hp, Hc, Ht, Ha, Hs⟩
  iapply take_step (G := K) (Step.finish h)
  isplitl [Hz]
  · iexact Hz
  iintro Hz
  imod allocate $$ He with #I
  ihave Hk := save proof (sched h) $$ Hs
  iapply resume_final S decode start (i := sched h) (j := proc) (m := ())
    (back := false) (h := (sched h, h, false)) ⟨rfl, rfl⟩
  isplitl [Hk]
  · iexact Hk
  isplitl [Ht Ha]
  · isplitl [Ht]
    · iexact Ht
    · iexact Ha
  isplitl [Hc]
  · iexact Hc
  isplitl [Hp]
  · iapply leave S
    iexact Hp
  isplit
  · ipureintro
    exact ⟨rfl, rfl⟩
  · isplitl []
    · iexact I
    · iexact Hz

end NoStepIndex.CallStudy.Machine

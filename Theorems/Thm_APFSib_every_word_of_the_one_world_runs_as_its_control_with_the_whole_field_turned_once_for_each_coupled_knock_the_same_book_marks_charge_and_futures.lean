/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_every_word_of_the_one_world_runs_as_its_control_with_the_whole_field_turned_once_for_each_coupled_knock_the_same_book_marks_charge_and_futures
title: Every word of the one world runs as its control, with the whole field turned once for each coupled knock: the
 same book, marks, charge and futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 20:59 Pacific: "seeker buys, you do it", read as "the Seeker is busy, you do
 it", of Sib 558's question to the Seeker: is there a native word on the served receiver that turns the field at
 one place only, and does a paid test read it. Seeker 224 (Closet 0ee80ff): one pair of served histories, the
 coupled knock beside the same two mark knocks, the same paid futures. APFOne.CornerScalar (Seeker 097's
 certificate): a nonzero whole-field multiple commutes with every fragment's execution and keeps the physical
 class.
status: PROVED (standard axioms). On the one world of record (APFOne: the tied grid joined with the world of marks),
 for every word and every start, at every context.
statement: (1) The coupled knock from any state is the two knock wires of the marks from that state, with the whole
 field turned by the unit. (2) Every word runs from a state to an end exactly when its control runs from that state
 to a state whose whole field, turned once for each coupled knock of the word, gives that end. (3) The word and
 its control end with the same book of the grid and the same marks. (4) The control keeps exactly the records the
 word keeps. (5) For every further word, the word then it and the control then it are alike in the class of record:
 the same execution and the same whole charge. (6) The word's end and the control's end have one physical class.
note: What it shows. On the world of record the coupled knock acts on the field only as a turn of the whole field,
 in every history, wherever it stands in a word: no further word and no charge tells a word from its control. So no
 paid test reads the coupled knock's turn, and the knock turns no part of the field alone. This generalizes Seeker
 224's pair to every word and every start. It does not say that no other word turns part of the field: the one
 world's other field fragments are the ticks (one relay at every place, no links) and the makings (a way kept at
 one place and side, nought elsewhere, with its record kept); neither is a turn, and that no word of them turns
 part of the field is not shown here. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AWordOfTheOneWorldAndItsControlEachCoupledKnockReplacedByTheTwoKnockWiresOfTheMarksAndTheCountOfItsCoupledKnocks
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFSib.KnockAndControl

open APFOne

/-! ## A whole-field multiple and the fragments -/

theorem made_of_a_multiple (n : ℤ × ℤ) (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (CornerScalar.field n F) = CornerScalar.field n (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a = p <;> by_cases e : b = p <;>
    simp [madeF, madeFirstF, madeSecondF, h, e, CornerScalar.field, CornerScalar.joint, CornerScalar.num,
      TwoWays.cmul, TwoWays.gainFirst, TwoWays.gainSecond, MarkWorld.partOn, zeroJ]

theorem side_of_a_multiple (n : ℤ × ℤ) (hn : n ≠ (0, 0)) (s : Bool) (v : Num4) :
    MarkWorld.SideOpen s (CornerScalar.num n v) ↔ MarkWorld.SideOpen s v := by
  rw [CornerScalar.num, TwoWays.a_side_of_a_multiple_is_open_iff]
  have h : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
    by_cases h : n.1 = 0
    · exact Or.inr (fun g => hn (Prod.ext h g))
    · exact Or.inl h
  simp [h]

theorem held_of_a_multiple (n : ℤ × ℤ) (hn : n ≠ (0, 0)) (v : Num4) :
    CornerScalar.num n v ≠ ⟨0, 0, 0, 0⟩ ↔ v ≠ ⟨0, 0, 0, 0⟩ := by
  rw [TwoWays.something_is_held_iff_a_side_is_open, TwoWays.something_is_held_iff_a_side_is_open,
    side_of_a_multiple n hn, side_of_a_multiple n hn]

theorem open_of_a_multiple (n : ℤ × ℤ) (hn : n ≠ (0, 0)) (w s : Bool) (p : V3) (F : JField) :
    openAt w p s (CornerScalar.field n F) ↔ openAt w p s F := by
  cases w <;> cases s <;>
    simp [openAt, openFirstAt, openSecondAt, TwoWays.firstOpen, TwoWays.secondOpen,
      CornerScalar.field, CornerScalar.joint, held_of_a_multiple n hn, side_of_a_multiple n hn]

theorem pair_open_of_a_multiple (n : ℤ × ℤ) (hn : n ≠ (0, 0)) (p : V3) (s : Bool) (F : JField) :
    openPairAt p s (CornerScalar.field n F) ↔ openPairAt p s F := by
  change gainPair s (CornerScalar.joint n _) ≠ zeroJ ↔ _
  rw [CornerScalar.project]
  have eq0 (v : Num4) : CornerScalar.num n v = ⟨0, 0, 0, 0⟩ ↔ v = ⟨0, 0, 0, 0⟩ :=
    not_iff_not.mp (held_of_a_multiple n hn v)
  simp [openPairAt, pairOpen, CornerScalar.joint, zeroJ, Prod.ext_iff, eq0]

/-- Every fragment runs from a whole-field multiple of a state exactly when it runs from the state, and leaves the
multiple of what it leaves. -/
theorem every_fragment_carries_a_whole_field_multiple (n : ℤ × ℤ) (hn : n ≠ (0, 0)) {g h : APFOne.Ctx}
    (f : APFOne.Fr g h) (x : APFOne.St g) :
    (APFOne.runs f (CornerScalar.state n x) ↔ APFOne.runs f x) ∧
      APFOne.act f (CornerScalar.state n x) = CornerScalar.state n (APFOne.act f x) := by
  cases f with
  | marks a f => cases f <;> exact ⟨Iff.rfl, rfl⟩
  | knockBoth g => exact ⟨Iff.rfl, Prod.ext (Prod.ext rfl (CornerScalar.turn n _)) rfl⟩
  | grid b f =>
    cases f with
    | rd | rdPair => exact ⟨Iff.rfl, rfl⟩
    | tick1 => exact ⟨Iff.rfl, Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).1) rfl⟩
    | tick2 => exact ⟨Iff.rfl, Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).2) rfl⟩
    | mk w p s =>
      exact ⟨open_of_a_multiple n hn w s p _, Prod.ext (Prod.ext rfl (made_of_a_multiple n w s p _)) rfl⟩
    | mkPair p s =>
      refine ⟨pair_open_of_a_multiple n hn p s _, Prod.ext (Prod.ext rfl ?_) rfl⟩
      change onlyAtJ p p (gainPair s (CornerScalar.joint n _)) = CornerScalar.field n (onlyAtJ p p _)
      rw [CornerScalar.project, CornerScalar.localized]

/-! ## Execution carries a whole-field multiple -/

theorem executes_carries_a_multiple (n : ℤ × ℤ) (hn : n ≠ (0, 0)) {g h : APFOne.Ctx}
    (w : Word APFOne.Fr g h) : ∀ (x : APFOne.St g) (y : APFOne.St h), Executes APFOne.step w x y →
      Executes APFOne.step w (CornerScalar.state n x) (CornerScalar.state n y) := by
  induction w with
  | nil g => intro x y e; exact congrArg (CornerScalar.state n) e
  | cons f u ih =>
    rintro x y ⟨m, ⟨hr, hm⟩, t⟩
    have a := every_fragment_carries_a_whole_field_multiple n hn f x
    refine ⟨CornerScalar.state n m, ⟨a.1.mpr hr, ?_⟩, ih m y t⟩
    rw [a.2, hm]

theorem executes_from_a_multiple (n : ℤ × ℤ) (hn : n ≠ (0, 0)) {g h : APFOne.Ctx}
    (w : Word APFOne.Fr g h) : ∀ (x : APFOne.St g) (z : APFOne.St h),
      Executes APFOne.step w (CornerScalar.state n x) z →
        ∃ y, Executes APFOne.step w x y ∧ z = CornerScalar.state n y := by
  induction w with
  | nil g => intro x z e; exact ⟨x, rfl, Eq.symm e⟩
  | cons f u ih =>
    rintro x z ⟨m, ⟨hr, hm⟩, t⟩
    have a := every_fragment_carries_a_whole_field_multiple n hn f x
    rw [hm, a.2] at t
    obtain ⟨y, hy, rfl⟩ := ih _ _ t
    exact ⟨y, ⟨APFOne.act f x, ⟨a.1.mp hr, rfl⟩, hy⟩, rfl⟩

/-- Execution ends in one state: each fragment leaves one state. -/
theorem executes_has_one_end {g h : APFOne.Ctx} (w : Word APFOne.Fr g h) :
    ∀ (x : APFOne.St g) (y y' : APFOne.St h), Executes APFOne.step w x y → Executes APFOne.step w x y' →
      y = y' := by
  induction w with
  | nil g => intro x y y' e e'; exact Eq.trans (Eq.symm e) e'
  | cons f u ih =>
    rintro x y y' ⟨m, ⟨_, hm⟩, t⟩ ⟨m', ⟨_, hm'⟩, t'⟩
    subst hm
    subst hm'
    exact ih _ _ _ t t'

theorem executes_carries_turns (k : ℕ) {g h : APFOne.Ctx} (w : Word APFOne.Fr g h) (x : APFOne.St g)
    (y : APFOne.St h) (e : Executes APFOne.step w x y) :
    Executes APFOne.step w ((CornerScalar.state (g := g) (0, 1))^[k] x)
      ((CornerScalar.state (g := h) (0, 1))^[k] y) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    have ex : (CornerScalar.state (g := g) (0, 1))^[k + 1] x =
        CornerScalar.state (0, 1) ((CornerScalar.state (g := g) (0, 1))^[k] x) :=
      Function.iterate_succ_apply' _ _ _
    have ey : (CornerScalar.state (g := h) (0, 1))^[k + 1] y =
        CornerScalar.state (0, 1) ((CornerScalar.state (g := h) (0, 1))^[k] y) :=
      Function.iterate_succ_apply' _ _ _
    rw [ex, ey]
    exact executes_carries_a_multiple (0, 1) (by decide) w _ _ ih

theorem executes_from_turns (k : ℕ) {g h : APFOne.Ctx} (w : Word APFOne.Fr g h) (x : APFOne.St g)
    (z : APFOne.St h) (e : Executes APFOne.step w ((CornerScalar.state (g := g) (0, 1))^[k] x) z) :
    ∃ y, Executes APFOne.step w x y ∧ z = (CornerScalar.state (g := h) (0, 1))^[k] y := by
  induction k generalizing z with
  | zero => exact ⟨z, e, rfl⟩
  | succ k ih =>
    have ex : (CornerScalar.state (g := g) (0, 1))^[k + 1] x =
        CornerScalar.state (0, 1) ((CornerScalar.state (g := g) (0, 1))^[k] x) :=
      Function.iterate_succ_apply' _ _ _
    rw [ex] at e
    obtain ⟨y1, h1, rfl⟩ := executes_from_a_multiple (0, 1) (by decide) w _ z e
    obtain ⟨y, hy, rfl⟩ := ih y1 h1
    exact ⟨y, hy, (Function.iterate_succ_apply' _ _ _).symm⟩

/-! ## The coupled knock and the two knock wires -/

/-- The grid's turn of the whole field is the whole-field multiple by the unit. -/
theorem the_whole_turn_is_the_multiple_by_the_unit (F : JField) :
    APFOne.turnField F = CornerScalar.field (0, 1) F := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [CornerScalar.field, CornerScalar.joint, CornerScalar.num, APFOne.turnField, APFOne.turnJ, turnInPlace,
      qmul, APFOne.uTurn, TwoWays.cmul]

/-- **1.** The coupled knock from any state is the two knock wires of the marks from that state, with the whole
field turned by the unit. -/
theorem the_coupled_knock_is_its_two_wires_with_the_whole_field_turned (a : APFOne.GCtx)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    ∃ z, Executes APFOne.step (liftMarks a knockBothWord) x z ∧
      APFOne.act (APFOne.Fr.knockBoth a) x = CornerScalar.state (0, 1) z := by
  refine ⟨_, (the_coupled_step_does_on_the_marks_what_the_knock_of_both_does_and_keeps_the_same_records
    (a, APFMark.Inside.twoModulators) a x).1, ?_⟩
  exact Prod.ext (Prod.ext rfl (the_whole_turn_is_the_multiple_by_the_unit _)) rfl

/-- **2.** Every word runs from a state to an end exactly when its control runs from that state to a state whose
whole field, turned once for each coupled knock of the word, gives that end. -/
theorem every_word_runs_as_its_control_with_the_whole_field_turned_once_for_each_knock
    {g h : APFOne.Ctx} (w : Word APFOne.Fr g h) :
    ∀ (x : APFOne.St g) (y : APFOne.St h), Executes APFOne.step w x y ↔
      ∃ z, Executes APFOne.step (control w) x z ∧ y = (CornerScalar.state (g := h) (0, 1))^[knocks w] z := by
  induction w with
  | nil g =>
    intro x y
    constructor
    · intro e; exact ⟨x, rfl, Eq.symm e⟩
    · rintro ⟨z, e, rfl⟩; exact e
  | cons f u ih =>
    intro x y
    cases f with
    | grid b f0 =>
      have hc : control (Word.cons (APFOne.Fr.grid b f0) u) = Word.cons (APFOne.Fr.grid b f0) (control u) := rfl
      have hk : knocks (Word.cons (APFOne.Fr.grid b f0) u) = knocks u := by simp [knocks, knockOf]
      rw [hc, hk]
      constructor
      · rintro ⟨m, hs, t⟩
        obtain ⟨z, hz, rfl⟩ := (ih m y).mp t
        exact ⟨z, ⟨m, hs, hz⟩, rfl⟩
      · rintro ⟨z, ⟨m, hs, hz⟩, rfl⟩
        exact ⟨m, hs, (ih m _).mpr ⟨z, hz, rfl⟩⟩
    | marks a f0 =>
      have hc : control (Word.cons (APFOne.Fr.marks a f0) u) = Word.cons (APFOne.Fr.marks a f0) (control u) := rfl
      have hk : knocks (Word.cons (APFOne.Fr.marks a f0) u) = knocks u := by simp [knocks, knockOf]
      rw [hc, hk]
      constructor
      · rintro ⟨m, hs, t⟩
        obtain ⟨z, hz, rfl⟩ := (ih m y).mp t
        exact ⟨z, ⟨m, hs, hz⟩, rfl⟩
      · rintro ⟨z, ⟨m, hs, hz⟩, rfl⟩
        exact ⟨m, hs, (ih m _).mpr ⟨z, hz, rfl⟩⟩
    | knockBoth a =>
      have hc : control (Word.cons (APFOne.Fr.knockBoth a) u) = (liftMarks a knockBothWord).append (control u) :=
        rfl
      have hk : knocks (Word.cons (APFOne.Fr.knockBoth a) u) = knocks u + 1 := by
        simp [knocks, knockOf, Nat.add_comm]
      rw [hc, hk]
      obtain ⟨z0, hz0, hact⟩ := the_coupled_knock_is_its_two_wires_with_the_whole_field_turned a x
      constructor
      · rintro ⟨m, ⟨_, hm⟩, t⟩
        rw [hm, hact] at t
        obtain ⟨y1, hy1, rfl⟩ := executes_from_a_multiple (0, 1) (by decide) u z0 y t
        obtain ⟨z, hz, rfl⟩ := (ih z0 y1).mp hy1
        exact ⟨z, (executes_append APFOne.step _ _ x z).mpr ⟨z0, hz0, hz⟩, (Function.iterate_succ_apply' _ _ _).symm⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨z1, h1, h2⟩ := (executes_append APFOne.step _ _ x z).mp hz
        have e : z1 = z0 := executes_has_one_end _ x z1 z0 h1 hz0
        subst e
        have hu : Executes APFOne.step u z1 ((CornerScalar.state (0, 1))^[knocks u] z) := (ih z1 _).mpr ⟨z, h2, rfl⟩
        have hu' := executes_carries_a_multiple (0, 1) (by decide) u _ _ hu
        rw [← Function.iterate_succ_apply' (CornerScalar.state (0, 1)) (knocks u) z] at hu'
        refine ⟨APFOne.act (APFOne.Fr.knockBoth a) x, ⟨trivial, rfl⟩, ?_⟩
        rw [hact]
        exact hu'

/-! ## The book, the marks and the field -/

theorem turns_keep_the_book_and_the_marks (k : ℕ) {g : APFOne.Ctx} (z : APFOne.St g) :
    ((CornerScalar.state (g := g) (0, 1))^[k] z).1.1 = z.1.1 ∧
      ((CornerScalar.state (g := g) (0, 1))^[k] z).2 = z.2 ∧
      ((CornerScalar.state (g := g) (0, 1))^[k] z).1.2 = APFOne.turnField^[k] z.1.2 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have e : (CornerScalar.state (g := g) (0, 1))^[k + 1] z =
        CornerScalar.state (0, 1) ((CornerScalar.state (g := g) (0, 1))^[k] z) :=
      Function.iterate_succ_apply' _ _ _
    have e' : APFOne.turnField^[k + 1] z.1.2 = APFOne.turnField (APFOne.turnField^[k] z.1.2) :=
      Function.iterate_succ_apply' _ _ _
    rw [e, e', the_whole_turn_is_the_multiple_by_the_unit, ← ih.2.2]
    exact ⟨ih.1, ih.2.1, rfl⟩

/-- **3.** The word and its control end with the same book of the grid and the same marks; the word's field is
the control's, turned whole once for each coupled knock. -/
theorem the_word_and_its_control_end_with_one_book_and_the_same_marks {g h : APFOne.Ctx}
    (w : Word APFOne.Fr g h) (x : APFOne.St g) (y z : APFOne.St h) (hy : Executes APFOne.step w x y)
    (hz : Executes APFOne.step (control w) x z) :
    y.1.1 = z.1.1 ∧ y.2 = z.2 ∧ y.1.2 = APFOne.turnField^[knocks w] z.1.2 := by
  obtain ⟨z', hz', rfl⟩ := (every_word_runs_as_its_control_with_the_whole_field_turned_once_for_each_knock w x y).mp hy
  rw [executes_has_one_end _ x z' z hz' hz]
  exact turns_keep_the_book_and_the_marks _ z

/-! ## The charge -/

theorem kept_by_an_appended_word (g0 : APFOne.Ctx) {g h k : APFOne.Ctx} (w : Word APFOne.Fr g h)
    (u : Word APFOne.Fr h k) :
    keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 (w.append u) =
      keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 w ∪
        keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 u := by
  induction w with
  | nil _ => simp [Word.append, keptByFragments]
  | cons f w ih => simp [Word.append, keptByFragments, ih, Finset.union_assoc]

theorem kept_by_a_fragments_control (g0 : APFOne.Ctx) {g h : APFOne.Ctx} (f : APFOne.Fr g h) :
    keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 (ctrlFrag f) = APFOne.keptFrag g0 g h f := by
  cases f with
  | grid b f0 => simp [ctrlFrag, keptByFragments]
  | marks a f0 => simp [ctrlFrag, keptByFragments]
  | knockBoth a =>
    show keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 (liftMarks a knockBothWord) = _
    rw [a_carried_marks_word_keeps_what_it_keeps_alone]
    simp only [knockBothWord, keptByFragments, Finset.union_empty, APFOne.keptFrag]
    rw [Finset.union_comm]

/-- **4.** The control keeps exactly the records the word keeps. -/
theorem the_control_keeps_exactly_what_the_word_keeps (g0 : APFOne.Ctx) {g h : APFOne.Ctx}
    (w : Word APFOne.Fr g h) :
    keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 (control w) =
      keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 w := by
  induction w with
  | nil _ => rfl
  | cons f u ih =>
    show keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 ((ctrlFrag f).append (control u)) = _
    rw [kept_by_an_appended_word, ih, kept_by_a_fragments_control]
    rfl

/-! ## Every further word -/

/-- **5.** For every further word, the word then it and the control then it are alike in the class of record: the
same execution and the same whole charge. -/
theorem every_further_word_is_alike_after_the_word_and_after_its_control (C : NNReal) {g h k : APFOne.Ctx}
    (x : APFOne.St g) (w : Word APFOne.Fr g h) (u : Word APFOne.Fr h k) :
    APFOne.InClass C g x ⟨k, w.append u⟩ ↔ APFOne.InClass C g x ⟨k, (control w).append u⟩ := by
  have hres : APFOne.resource g ⟨k, w.append u⟩ = APFOne.resource g ⟨k, (control w).append u⟩ := by
    show keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g (w.append u) =
      keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g ((control w).append u)
    rw [kept_by_an_appended_word, kept_by_an_appended_word, the_control_keeps_exactly_what_the_word_keeps]
  show (∃ y, Executes APFOne.step (w.append u) x y) ∧
      APFOne.calibration g (APFOne.resource g ⟨k, w.append u⟩) ≤ APFOne.cap C g ↔
    (∃ y, Executes APFOne.step ((control w).append u) x y) ∧
      APFOne.calibration g (APFOne.resource g ⟨k, (control w).append u⟩) ≤ APFOne.cap C g
  rw [hres]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨m, hm, hu⟩ := (executes_append APFOne.step w u x y).mp hy
    obtain ⟨z, hz, rfl⟩ :=
      (every_word_runs_as_its_control_with_the_whole_field_turned_once_for_each_knock w x m).mp hm
    obtain ⟨y', hy', -⟩ := executes_from_turns (knocks w) u z y hu
    exact ⟨y', (executes_append APFOne.step (control w) u x y').mpr ⟨z, hz, hy'⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, hu⟩ := (executes_append APFOne.step (control w) u x y).mp hy
    exact ⟨_, (executes_append APFOne.step w u x _).mpr
      ⟨_, (every_word_runs_as_its_control_with_the_whole_field_turned_once_for_each_knock w x _).mpr ⟨z, hz, rfl⟩,
        executes_carries_turns (knocks w) u z y hu⟩⟩

/-! ## One physical class -/

theorem turns_keep_the_physical_class (C : NNReal) (k : ℕ) {g : APFOne.Ctx} (z : APFOne.St g) :
    APFB01.physicalClass (APFOne.InClass C g) ((CornerScalar.state (g := g) (0, 1))^[k] z) =
      APFB01.physicalClass (APFOne.InClass C g) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : (CornerScalar.state (g := g) (0, 1))^[k + 1] z =
        CornerScalar.state (0, 1) ((CornerScalar.state (g := g) (0, 1))^[k] z) :=
      Function.iterate_succ_apply' _ _ _
    rw [e, CornerScalar.physical C (0, 1) (by decide), ih]

/-- **6.** The word's end and the control's end have one physical class. -/
theorem the_word_and_its_control_end_in_one_physical_class (C : NNReal) {g h : APFOne.Ctx}
    (w : Word APFOne.Fr g h) (x : APFOne.St g) (y z : APFOne.St h) (hy : Executes APFOne.step w x y)
    (hz : Executes APFOne.step (control w) x z) :
    APFB01.physicalClass (APFOne.InClass C h) y = APFB01.physicalClass (APFOne.InClass C h) z := by
  obtain ⟨z', hz', rfl⟩ := (every_word_runs_as_its_control_with_the_whole_field_turned_once_for_each_knock w x y).mp hy
  rw [executes_has_one_end _ x z' z hz' hz]
  exact turns_keep_the_physical_class C _ z

end APFSib.KnockAndControl

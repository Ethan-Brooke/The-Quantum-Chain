/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step
title: In the one world each world's words run and bill as they do alone, what can follow alone can follow there, and the coupled step does on the marks what the knock of both does, keeps the same records, turns the grid's field touching no record of the grid, leaves what the grid can gain and how it makes as it was, and keeps the modulators and the grid in step
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 18:52 Pacific time: "Can we out the two biggest worlds together
 into one world that all works together? And then keep building off of it?" A direction. No ruling.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld. Nothing is derived from
 the inputs. The declared forms are not checked of the one world here.
statement: in words.
 1. A word of the grid, carried into the one world, runs from a state exactly when it runs in the grid, and
    leaves the marks as they were. The same for a word of the marks, which leaves the grid as it was.
 2. What a carried word keeps is what it keeps alone, so its bill is its bill alone.
 3. A word that can follow a state in the grid, or in the marks, can follow in the one world.
 4. The coupled step does on the marks what the two knock wires do, one after the other, and keeps the
    same records as the word of those two wires.
 5. The coupled step keeps no record of the grid, changes none, and so changes no grid reading.
 6. The grid's turn commutes with every making of a way and of the pair, leaves every side the grid can
    gain open or shut as it was, so every grid fragment runs after it exactly where it ran before; four
    turns bring the field back.
 7. With both rings settled, if the first way's number at a pair of places is what the two modulators read
    as, it still is after the coupled step.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Theorems.Thm_APFMark_two_modulators_read_as_the_number_of_a_place_of_the_grid_world_a_knock_of_both_is_its_common_turn_and_a_gain_of_a_side_keeps_one_modulator_and_drops_the_other

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- 1a. A grid word runs in the one world exactly as alone, and leaves the marks. -/
theorem a_grid_word_runs_in_the_one_world_exactly_as_alone (b : MCtx) {a a' : GCtx}
    (w : Word APFPaper6.TiedGrid.Fr a a') (y : APFMark.Words.St b) :
    ∀ (x : APFPaper6.TiedGrid.St) (z : St (a', b)),
      Executes step (liftGrid b w) ((x, y) : St (a, b)) z ↔
        Executes APFPaper6.TiedGrid.step w x z.1 ∧ z.2 = y := by
  induction w with
  | nil a =>
      intro x z
      simp only [liftGrid, Executes]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2.symm
  | cons f w ih =>
      intro x z
      simp only [liftGrid, Executes]
      constructor
      · rintro ⟨m, ⟨hr, rfl⟩, hw⟩
        obtain ⟨h1, h2⟩ := (ih _ z).mp hw
        exact ⟨⟨_, ⟨hr, rfl⟩, h1⟩, h2⟩
      · rintro ⟨⟨m, ⟨hr, rfl⟩, h1⟩, h2⟩
        exact ⟨_, ⟨hr, rfl⟩, (ih _ z).mpr ⟨h1, h2⟩⟩

/-- 1b. A marks word runs in the one world exactly as alone, and leaves the grid. -/
theorem a_marks_word_runs_in_the_one_world_exactly_as_alone (a : GCtx) {b b' : MCtx}
    (w : Word APFMark.Words.Fr b b') (x : APFPaper6.TiedGrid.St) :
    ∀ (y : APFMark.Words.St b) (z : St (a, b')),
      Executes step (liftMarks a w) ((x, y) : St (a, b)) z ↔
        Executes APFMark.Words.step w y z.2 ∧ z.1 = x := by
  induction w with
  | nil b =>
      intro y z
      simp only [liftMarks, Executes]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h2.symm h1
  | cons f w ih =>
      intro y z
      simp only [liftMarks, Executes]
      constructor
      · rintro ⟨m, ⟨hr, rfl⟩, hw⟩
        obtain ⟨h1, h2⟩ := (ih _ z).mp hw
        exact ⟨⟨_, ⟨hr, rfl⟩, h1⟩, h2⟩
      · rintro ⟨⟨m, ⟨hr, rfl⟩, h1⟩, h2⟩
        exact ⟨_, ⟨hr, rfl⟩, (ih _ z).mpr ⟨h1, h2⟩⟩

/-- 2a. What a carried grid word keeps is what it keeps alone. -/
theorem a_carried_grid_word_keeps_what_it_keeps_alone (g0 : Ctx) (b : MCtx) {a a' : GCtx}
    (w : Word APFPaper6.TiedGrid.Fr a a') :
    keptByFragments (Rec := Rec) keptFrag g0 (liftGrid b w) =
      (keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g0.1 w).map
        (inlE g0) := by
  induction w with
  | nil a => simp [liftGrid, keptByFragments]
  | cons f w ih =>
      simp only [liftGrid, keptByFragments, ih, Finset.map_union]
      rfl

/-- 2b. What a carried marks word keeps is what it keeps alone. -/
theorem a_carried_marks_word_keeps_what_it_keeps_alone (g0 : Ctx) (a : GCtx) {b b' : MCtx}
    (w : Word APFMark.Words.Fr b b') :
    keptByFragments (Rec := Rec) keptFrag g0 (liftMarks a w) =
      (keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag g0.2 w).map
        (inrE g0) := by
  induction w with
  | nil b => simp [liftMarks, keptByFragments]
  | cons f w ih =>
      simp only [liftMarks, keptByFragments, ih, Finset.map_union]
      rfl

/-- 3a. What can follow a state in the grid can follow in the one world. -/
theorem what_can_follow_in_the_grid_can_follow_in_the_one_world (C : NNReal) (a : GCtx) (b : MCtx)
    (x : APFPaper6.TiedGrid.St) (y : APFMark.Words.St b) (w : WordFrom APFPaper6.TiedGrid.Fr a)
    (h : APFPaper6.TiedGrid.InClass C a x w) :
    InClass C (a, b) ((x, y) : St (a, b)) ⟨(w.1, b), liftGrid b w.2⟩ := by
  obtain ⟨⟨z, hz⟩, hb⟩ := h
  refine ⟨⟨((z, y) : St (w.1, b)),
    (a_grid_word_runs_in_the_one_world_exactly_as_alone b w.2 y x (z, y)).mpr ⟨hz, rfl⟩⟩, ?_⟩
  show (((keptByFragments (Rec := Rec) keptFrag (a, b) (liftGrid b w.2)).card : ℕ) : NNReal) ≤
    C + APFMark.Words.cap b
  rw [a_carried_grid_word_keeps_what_it_keeps_alone, Finset.card_map]
  exact le_trans hb (le_add_of_nonneg_right (by simp))

/-- 3b. What can follow a state in the marks can follow in the one world. -/
theorem what_can_follow_in_the_marks_can_follow_in_the_one_world (C : NNReal) (a : GCtx) (b : MCtx)
    (x : APFPaper6.TiedGrid.St) (y : APFMark.Words.St b) (w : WordFrom APFMark.Words.Fr b)
    (h : APFMark.Words.InClass b y w) :
    InClass C (a, b) ((x, y) : St (a, b)) ⟨(a, w.1), liftMarks a w.2⟩ := by
  obtain ⟨⟨z, hz⟩, hb⟩ := h
  refine ⟨⟨((x, z) : St (a, w.1)),
    (a_marks_word_runs_in_the_one_world_exactly_as_alone a w.2 x y (x, z)).mpr ⟨hz, rfl⟩⟩, ?_⟩
  show (((keptByFragments (Rec := Rec) keptFrag (a, b) (liftMarks a w.2)).card : ℕ) : NNReal) ≤
    C + APFMark.Words.cap b
  rw [a_carried_marks_word_keeps_what_it_keeps_alone, Finset.card_map]
  exact le_trans hb (le_add_of_nonneg_left (by simp))

/-- 4. The coupled step does on the marks what the two knock wires do, and keeps the same records as
the word of those two wires. -/
theorem the_coupled_step_does_on_the_marks_what_the_knock_of_both_does_and_keeps_the_same_records
    (g0 : Ctx) (a : GCtx) (x : St (a, APFMark.Inside.twoModulators)) :
    Executes step (liftMarks a knockBothWord) x
        ((x.1, (act (Fr.knockBoth a) x).2) : St (a, APFMark.Inside.twoModulators)) ∧
      keptFrag g0 _ _ (Fr.knockBoth a) =
        keptByFragments (Rec := Rec) keptFrag g0 (liftMarks a knockBothWord) := by
  constructor
  · rcases x with ⟨x1, z⟩
    refine (a_marks_word_runs_in_the_one_world_exactly_as_alone a knockBothWord x1 z _).mpr ⟨?_, rfl⟩
    have e := APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two
    refine ⟨_, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, ?_⟩
    show APFMark.Inside.runWire APFMark.Inside.twoModulators.dims APFMark.Inside.knockFirstWire
        (APFMark.Inside.runWire APFMark.Inside.twoModulators.dims APFMark.Inside.knockSecondWire z) =
      APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)
    rw [(e _).2, (e _).1]
  · rw [a_carried_marks_word_keeps_what_it_keeps_alone]
    simp only [knockBothWord, keptByFragments, Finset.union_empty, keptFrag]
    rw [Finset.union_comm]

/-- 5. The coupled step keeps no record of the grid, changes none, and changes no grid reading. -/
theorem the_coupled_step_keeps_no_record_of_the_grid_and_changes_none (g0 : Ctx) (a : GCtx)
    (x : St (a, APFMark.Inside.twoModulators)) :
    (∀ r : APFPaper6.TiedGrid.Rc, (Sum.inl r : Rec g0) ∉ keptFrag g0 _ _ (Fr.knockBoth a)) ∧
      (act (Fr.knockBoth a) x).1.1 = x.1.1 ∧
      ∀ (c : GCtx) (d : APFPaper6.TiedGrid.Dn),
        APFPaper6.TiedGrid.readSide c d (act (Fr.knockBoth a) x).1 = APFPaper6.TiedGrid.readSide c d x.1 := by
  refine ⟨?_, rfl, ?_⟩
  · intro r hr
    simp only [keptFrag, Finset.mem_map, inrE, Function.Embedding.coeFn_mk] at hr
    obtain ⟨_, _, h⟩ := hr
    exact Sum.inr_ne_inl h
  · intro c d
    cases d <;> rfl

theorem turn_eq (q : Num4) : turnInPlace uTurn q = ⟨-q.x, q.r, -q.z, q.y⟩ := by
  ext <;> simp [turnInPlace, qmul, uTurn]

theorem turn_eq_zero_iff (q : Num4) : turnInPlace uTurn q = ⟨0, 0, 0, 0⟩ ↔ q = ⟨0, 0, 0, 0⟩ := by
  rw [turn_eq]
  constructor
  · intro h
    have h1 := congrArg Num4.r h; have h2 := congrArg Num4.x h
    have h3 := congrArg Num4.y h; have h4 := congrArg Num4.z h
    simp at h1 h2 h3 h4
    ext <;> simp [h1, h2, h3, h4]
  · intro h; subst h; rfl

theorem turnJ_zero : turnJ APFPaper6.TwoWaysGrid.zeroJ = APFPaper6.TwoWaysGrid.zeroJ := by
  simp [turnJ, APFPaper6.TwoWaysGrid.zeroJ, turn_eq]

theorem turn_partOn (s : Bool) (q : Num4) :
    turnInPlace uTurn (APFPaper6.MarkWorld.partOn s q) =
      APFPaper6.MarkWorld.partOn s (turnInPlace uTurn q) := by
  cases s <;> simp [APFPaper6.MarkWorld.partOn, turn_eq]

theorem turnJ_gainFirst (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    turnJ (APFPaper6.TwoWays.gainFirst s J) = APFPaper6.TwoWays.gainFirst s (turnJ J) := by
  cases s <;> simp [APFPaper6.TwoWays.gainFirst, turnJ, turn_eq]

theorem turnJ_gainSecond (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    turnJ (APFPaper6.TwoWays.gainSecond s J) = APFPaper6.TwoWays.gainSecond s (turnJ J) := by
  simp [APFPaper6.TwoWays.gainSecond, turnJ, turn_partOn]

theorem turnJ_gainPair (u : Bool) (J : APFPaper6.TwoWays.Joint2) :
    turnJ (APFPaper6.TwoWaysGrid.gainPair u J) = APFPaper6.TwoWaysGrid.gainPair u (turnJ J) := by
  cases u <;> simp [APFPaper6.TwoWaysGrid.gainPair, turnJ, turn_eq]

theorem turnJ_eq_zeroJ_iff (J : APFPaper6.TwoWays.Joint2) :
    turnJ J = APFPaper6.TwoWaysGrid.zeroJ ↔ J = APFPaper6.TwoWaysGrid.zeroJ := by
  rcases J with ⟨J1, J2⟩
  simp only [turnJ, APFPaper6.TwoWaysGrid.zeroJ, Prod.mk.injEq, turn_eq_zero_iff]

theorem sideOpen_turn (s : Bool) (q : Num4) :
    APFPaper6.MarkWorld.SideOpen s (turnInPlace uTurn q) ↔ APFPaper6.MarkWorld.SideOpen s q := by
  cases s <;> simp [APFPaper6.MarkWorld.SideOpen, turn_eq] <;> tauto

/-- 6a. The grid's turn commutes with every making of a way and of the pair. -/
theorem the_turn_commutes_with_every_making_of_the_grid :
    (∀ (w : Bool) (p : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField),
      turnField (APFPaper6.TwoWaysGrid.madeF w p s Ψ) =
        APFPaper6.TwoWaysGrid.madeF w p s (turnField Ψ)) ∧
    (∀ (p : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField),
      turnField (APFPaper6.TwoWaysGrid.madePairF p u Ψ) =
        APFPaper6.TwoWaysGrid.madePairF p u (turnField Ψ)) := by
  constructor
  · intro w p s Ψ
    funext p' q
    cases w
    · simp only [APFPaper6.TwoWaysGrid.madeF, APFPaper6.TwoWaysGrid.madeSecondF, turnField]
      split_ifs
      · exact turnJ_gainSecond s _
      · exact turnJ_zero
    · simp only [APFPaper6.TwoWaysGrid.madeF, APFPaper6.TwoWaysGrid.madeFirstF, turnField]
      split_ifs
      · exact turnJ_gainFirst s _
      · exact turnJ_zero
  · intro p u Ψ
    funext p' q
    simp only [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, turnField]
    split_ifs
    · exact turnJ_gainPair u _
    · exact turnJ_zero

/-- 6b. Every side the grid can gain is open or shut after the turn as it was before. -/
theorem what_the_grid_can_gain_is_the_same_after_the_turn :
    (∀ (w : Bool) (p : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField),
      APFPaper6.TwoWaysGrid.openAt w p s (turnField Ψ) ↔ APFPaper6.TwoWaysGrid.openAt w p s Ψ) ∧
    (∀ (p : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField),
      APFPaper6.TwoWaysGrid.openPairAt p u (turnField Ψ) ↔ APFPaper6.TwoWaysGrid.openPairAt p u Ψ) := by
  constructor
  · intro w p s Ψ
    cases w
    · simp only [APFPaper6.TwoWaysGrid.openAt, APFPaper6.TwoWaysGrid.openSecondAt,
        APFPaper6.TwoWays.secondOpen, turnField, turnJ, sideOpen_turn]
    · simp only [APFPaper6.TwoWaysGrid.openAt, APFPaper6.TwoWaysGrid.openFirstAt, turnField, turnJ]
      cases s <;> simp only [APFPaper6.TwoWays.firstOpen, ne_eq, turn_eq_zero_iff]
  · intro p u Ψ
    simp only [APFPaper6.TwoWaysGrid.openPairAt, APFPaper6.TwoWaysGrid.pairOpen, turnField, ne_eq]
    rw [← turnJ_gainPair, turnJ_eq_zeroJ_iff]

/-- 6c. Every grid fragment runs after the coupled step exactly where it ran before. -/
theorem every_grid_fragment_runs_after_the_turn_exactly_where_it_ran_before {c c' : GCtx}
    (f : APFPaper6.TiedGrid.Fr c c') (x : APFPaper6.TiedGrid.St) :
    APFPaper6.TiedGrid.runs f (x.1, turnField x.2) ↔ APFPaper6.TiedGrid.runs f x := by
  cases f with
  | rd => rfl
  | rdPair => rfl
  | mk w p s => exact (what_the_grid_can_gain_is_the_same_after_the_turn.1 w p s x.2)
  | mkPair p u => exact (what_the_grid_can_gain_is_the_same_after_the_turn.2 p u x.2)
  | tick1 => rfl
  | tick2 => rfl

/-- 6d. Four turns bring the field back. -/
theorem four_turns_bring_the_field_back (Ψ : APFPaper6.TwoWaysGrid.JField) :
    turnField (turnField (turnField (turnField Ψ))) = Ψ := by
  funext p q
  simp only [turnField, turnJ, turn_eq]
  rcases Ψ p q with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  simp

/-- 7. With both rings settled, the coupled step keeps the modulators and the grid in step. -/
theorem the_coupled_step_keeps_the_modulators_and_the_grid_in_step (a : GCtx) (p0 q0 : V3)
    (x : St (a, APFMark.Inside.twoModulators))
    (h1 : APFPaper5.K1.SideAndRing.held (APFMark.Inside.readsCell (APFMark.Inside.firstOf x.2)))
    (h2 : APFPaper5.K1.SideAndRing.held (APFMark.Inside.readsCell (APFMark.Inside.secondOf x.2)))
    (hA : Agree a p0 q0 x) :
    Agree a p0 q0 (act (Fr.knockBoth a) x) := by
  unfold Agree at hA ⊢
  show turnInPlace uTurn (x.1.2 p0 q0).1 =
    APFMark.Inside.numOfTwo
      (APFMark.Inside.firstOf (APFMark.Inside.knockFirst (APFMark.Inside.knockSecond x.2)))
      (APFMark.Inside.secondOf (APFMark.Inside.knockFirst (APFMark.Inside.knockSecond x.2)))
  rw [APFMark.Wired.in_one_context_a_knock_of_each_place_is_the_turn_in_place_by_the_unit x.2 h1 h2,
    hA]
  rfl

end APFOne

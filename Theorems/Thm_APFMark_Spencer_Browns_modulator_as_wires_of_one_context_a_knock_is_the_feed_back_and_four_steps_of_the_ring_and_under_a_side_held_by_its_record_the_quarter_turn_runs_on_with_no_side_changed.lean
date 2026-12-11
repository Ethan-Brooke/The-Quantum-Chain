/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
title: Spencer-Brown's modulator as wires of one context of the world of marks with anything inside: a knock is one step of the feed-back and four steps of the ring; given the cell inside the mark it reads as the archive's knock, a quarter turn of the two outputs, round in four knocks and no fewer; under a side held by its record the turning runs on with no side changed; and where the ring is given the side, a held side stills it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's "Yes" of 2026-11-26, 08:56 Pacific time, to this seat's question "Shall I bring the
 wires of pass 200 into this world next, so the feed-back the wave needs is a process in it and its
 record can be counted?" A direction. No ruling.
 CONSULTED FIRST. Thm_APFMark_Spencer_Browns_modulator_drawn_on_a_row_of_nine_places_... (pass 199),
 whose route is followed: what is drawn is read into the archive's side and ring, and the archive's
 theorems on the knock are used. Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_... (pass 187):
 one_input_given_to_a_settled_modulator and while_the_input_stays_a_settled_ring_stays are USED.
 Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_... : the archive's theorems on
 four knocks are USED. The theorem file of this pass on the feed-back.
status: every theorem is said of SUPPLIED data: the modulator's context of Def_APFMark_WiresAndTheFeedBack
 InTheWorldOfMarksWithAnythingInside and its wires. The knock is a supplied process, not a protocol;
 nothing here bills it. What the ring takes as its input is supplied, and both choices are shown.
 Nothing here is derived from the declared forms.
statement: PART 1. One step of the ring wire leaves the place's own cell and the cell inside its mark,
 and reads as the archive's ring step; any number of steps read as the archive's settling. PART 2,
 the ring given the cell inside the mark. A knock reads as the archive's knock; with the ring settled
 one knock is a quarter turn of the two outputs; four knocks put the reading back and no fewer do; the
 physical state is back after four knocks and not before. PART 3, the side. A knock leaves the place's
 own cell; the side after a knock; unheld, a knock turns the side over; held by its record, the side
 stays marked through any number of knocks while the ring turns on. PART 4, the ring given the side.
 Unheld, a knock reads as the archive's knock; held, with the ring settled, a knock changes nothing the
 side and ring read.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFMark_the_feed_back_of_a_mark_into_the_cell_inside_it_is_the_wave_unheld_the_side_turns_over_at_every_step_and_held_by_its_record_the_side_stays_while_the_wave_runs_on_unseen
import Theorems.Thm_APFMark_Spencer_Browns_modulator_drawn_on_a_row_of_nine_places_reads_as_the_archives_one_knock_is_one_quarter_turn_of_its_two_outputs_four_knocks_put_every_reading_back_and_the_marks_drawn_count_the_knocks
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFMark.Inside

open LawsOfForm APFPaper1.Enforce
open APFMark.Places (Row Proc)

/-! ## Part 1. The ring wire -/

/-- One step of the ring wire leaves the place's own cell and the cell inside its mark as drawn. -/
theorem one_step_of_the_ring_wire_leaves_the_places_cell_and_the_cell_inside_its_mark (a : Expr)
    (w : St modulator) :
    (runWire modulator.dims (ringWireIn a) w).1 0 = w.1 0 ∧
      (runWire modulator.dims (ringWireIn a) w).2 0 = w.2 0 := ⟨rfl, rfl⟩

/-- One step of the ring wire reads as the archive's ring step, with what its input expression reads
as the input. -/
theorem one_step_of_the_ring_wire_reads_as_the_archives_ring_step (a : Expr) (w : St modulator) :
    (fun k : Fin 8 => value ((runWire modulator.dims (ringWireIn a) w).2 k.succ)) =
      eightStep (eval (cellReads modulator.dims w) a) (fun k : Fin 8 => value (w.2 k.succ)) := by
  funext k
  have key := what_is_drawn_on_a_state_reads_as_the_archives_evaluation modulator.dims w
  fin_cases k <;> exact (key _).trans rfl

/-- Any number of steps of the ring wire leave the place's own cell and the cell inside its mark. -/
theorem steps_of_the_ring_wire_leave_the_places_cell_and_the_cell_inside_its_mark (a : Expr)
    (n : Nat) (w : St modulator) :
    ((runWire modulator.dims (ringWireIn a))^[n] w).1 0 = w.1 0 ∧
      ((runWire modulator.dims (ringWireIn a))^[n] w).2 0 = w.2 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hs : (runWire modulator.dims (ringWireIn a))^[n + 1] w =
        runWire modulator.dims (ringWireIn a) ((runWire modulator.dims (ringWireIn a))^[n] w) :=
      Function.iterate_succ_apply' _ n w
    obtain ⟨e1, e2⟩ :=
      one_step_of_the_ring_wire_leaves_the_places_cell_and_the_cell_inside_its_mark a
        ((runWire modulator.dims (ringWireIn a))^[n] w)
    rw [hs]
    exact ⟨e1.trans ih.1, e2.trans ih.2⟩

/-- Steps of the ring wire read as the archive's settling, where the input expression reads the same
whenever the place's own cell and the cell inside its mark are as they were. -/
theorem steps_of_the_ring_wire_read_as_the_archives_settling (a : Expr) (b : Bool)
    (w : St modulator)
    (hb : ∀ y : St modulator, y.1 0 = w.1 0 → y.2 0 = w.2 0 →
      eval (cellReads modulator.dims y) a = b) (n : Nat) :
    (fun k : Fin 8 => value (((runWire modulator.dims (ringWireIn a))^[n] w).2 k.succ)) =
      settle eightStep b n (fun k : Fin 8 => value (w.2 k.succ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : (runWire modulator.dims (ringWireIn a))^[n + 1] w =
        runWire modulator.dims (ringWireIn a) ((runWire modulator.dims (ringWireIn a))^[n] w) :=
      Function.iterate_succ_apply' _ n w
    obtain ⟨h1, h2⟩ :=
      steps_of_the_ring_wire_leave_the_places_cell_and_the_cell_inside_its_mark a n w
    have e3 := one_step_of_the_ring_wire_reads_as_the_archives_ring_step a
      ((runWire modulator.dims (ringWireIn a))^[n] w)
    rw [hb _ h1 h2, ih] at e3
    rw [hs]
    exact e3

/-! ## Part 2. The ring given the cell inside the mark -/

/-- A knock, with the ring given the cell inside the mark, reads as the archive's knock. -/
theorem a_knock_given_the_cell_reads_as_the_archives_knock (z : St modulator) :
    readsCell (knockIn cellIn z) = APFPaper5.K1.SideAndRing.knock (readsCell z) := by
  have f1 : value ((runWire modulator.dims (feedBack modulator 0 0) z).2 0) = !(value (z.2 0)) :=
    the_feed_back_of_a_mark_turns_the_cell_inside_it_over modulator 0 0
      the_modulators_place_has_a_mark_with_its_cell_inside z
  have f2 : (fun k : Fin 8 =>
      value ((runWire modulator.dims (feedBack modulator 0 0) z).2 k.succ)) =
      fun k : Fin 8 => value (z.2 k.succ) :=
    funext fun k => congrArg value
      (the_feed_back_leaves_every_other_cell_off_the_list_as_drawn modulator 0 0 z k.succ
        (Fin.succ_ne_zero k))
  have s2 := (steps_of_the_ring_wire_leave_the_places_cell_and_the_cell_inside_its_mark cellIn 4
    (runWire modulator.dims (feedBack modulator 0 0) z)).2
  have s3 := steps_of_the_ring_wire_read_as_the_archives_settling cellIn
    (value ((runWire modulator.dims (feedBack modulator 0 0) z).2 0))
    (runWire modulator.dims (feedBack modulator 0 0) z) (fun y _ h2 => congrArg value h2) 4
  rw [f1, f2] at s3
  exact Prod.ext ((congrArg value s2).trans f1) s3

/-- Any number of knocks read as that many of the archive's knocks. -/
theorem knocks_given_the_cell_read_as_the_archives_knocks (n : Nat) (z : St modulator) :
    readsCell ((knockIn cellIn)^[n] z) = APFPaper5.K1.SideAndRing.knock^[n] (readsCell z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      a_knock_given_the_cell_reads_as_the_archives_knock, ih]

/-- With the ring settled, one knock leaves it settled and is a quarter turn of the two outputs: the
first becomes the second turned over, and the second becomes the first. -/
theorem with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    APFPaper5.K1.SideAndRing.held (readsCell (knockIn cellIn z)) ∧
      (readsCell (knockIn cellIn z)).2 3 = !((readsCell z).2 7) ∧
      (readsCell (knockIn cellIn z)).2 7 = (readsCell z).2 3 := by
  have hne : (!(readsCell z).1) ≠ (readsCell z).1 := by
    cases (readsCell z).1 <;> decide
  obtain ⟨h1, _, h3⟩ := APFPaper5.K1.one_input_given_to_a_settled_modulator 4 (Nat.le_refl 4)
    (readsCell z).1 (!(readsCell z).1) (readsCell z).2 hz
  obtain ⟨q3, q7⟩ := h3 hne
  obtain ⟨a3, a7, _⟩ := APFPaper5.K1.quarterOn_apply (3 : Fin 8) 7 (by decide) (readsCell z).2
  rw [a_knock_given_the_cell_reads_as_the_archives_knock]
  exact ⟨h1, q3.trans a3, q7.trans a7⟩

/-- With the ring settled, four knocks put the reading back. -/
theorem with_the_ring_settled_four_knocks_put_the_reading_back (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    readsCell ((knockIn cellIn)^[4] z) = readsCell z := by
  rw [knocks_given_the_cell_read_as_the_archives_knocks]
  exact APFPaper5.K1.with_the_ring_in_the_state_four_knocks_put_everything_back _ hz

/-- With the ring settled, the reading is not back after one, two or three knocks. -/
theorem with_the_ring_settled_the_reading_is_not_back_before_four_knocks (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    ∀ n, 0 < n → n < 4 → readsCell ((knockIn cellIn)^[n] z) ≠ readsCell z := by
  have h1 : APFPaper5.K1.SideAndRing.knock (readsCell z) ≠ readsCell z := by
    intro e
    have e0 : (!(readsCell z).1) = (readsCell z).1 := congrArg Prod.fst e
    revert e0
    cases (readsCell z).1 <;> decide
  have h2 : APFPaper5.K1.SideAndRing.knock (APFPaper5.K1.SideAndRing.knock (readsCell z)) ≠
      readsCell z := by
    rw [← APFPaper5.K1.with_the_ring_in_the_state_the_keepers_answer_is_a_second_knock]
    exact (APFPaper5.K1.with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over
      (readsCell z) hz).2.2.2.2.2.1
  have h4 := APFPaper5.K1.with_the_ring_in_the_state_four_knocks_put_everything_back
    (readsCell z) hz
  intro n hn0 hn4
  rw [knocks_given_the_cell_read_as_the_archives_knocks]
  match n, hn0, hn4 with
  | 1, _, _ => exact h1
  | 2, _, _ => exact h2
  | 3, _, _ =>
    intro e3
    have e4 : APFPaper5.K1.SideAndRing.knock^[4] (readsCell z) =
        APFPaper5.K1.SideAndRing.knock (APFPaper5.K1.SideAndRing.knock^[3] (readsCell z)) :=
      Function.iterate_succ_apply' _ 3 _
    rw [e3] at e4
    exact h1 (e4.symm.trans h4)

/-! ## Part 3. The side -/

/-- A knock leaves the place's own cell as drawn: it leaves no mark at the place. -/
theorem a_knock_leaves_the_places_own_cell (a : Expr) (z : St modulator) :
    (knockIn a z).1 0 = z.1 0 :=
  (steps_of_the_ring_wire_leave_the_places_cell_and_the_cell_inside_its_mark a 4 _).1.trans
    (congrFun (the_feed_back_leaves_every_cell_of_a_place_as_drawn modulator 0 0 z) 0)

/-- Any number of knocks leave the place's own cell as drawn. -/
theorem knocks_leave_the_places_own_cell (a : Expr) (n : Nat) (z : St modulator) :
    ((knockIn a)^[n] z).1 0 = z.1 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', a_knock_leaves_the_places_own_cell, ih]

/-- The side after a knock: marked when the place's own cell is marked or the cell inside its mark
was. -/
theorem the_side_after_a_knock (a : Expr) (z : St modulator) :
    sideAt modulator.dims modulator.content 0 (knockIn a z) = (value (z.1 0) || value (z.2 0)) := by
  have e1 : (knockIn a z).1 0 = z.1 0 := a_knock_leaves_the_places_own_cell a z
  have e2 : value ((knockIn a z).2 0) = !(value (z.2 0)) :=
    (congrArg value (steps_of_the_ring_wire_leave_the_places_cell_and_the_cell_inside_its_mark a 4
      (runWire modulator.dims (feedBack modulator 0 0) z)).2).trans
      (the_feed_back_of_a_mark_turns_the_cell_inside_it_over modulator 0 0
        the_modulators_place_has_a_mark_with_its_cell_inside z)
  rw [the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
    the_modulators_place_has_a_mark_with_its_cell_inside, e1, e2, Bool.not_not]

/-- Unheld, a knock turns the side over. -/
theorem unheld_a_knock_turns_the_side_over (a : Expr) (z : St modulator)
    (h : value (z.1 0) = false) :
    sideAt modulator.dims modulator.content 0 (knockIn a z) =
      !(sideAt modulator.dims modulator.content 0 z) := by
  rw [the_side_after_a_knock, the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
    the_modulators_place_has_a_mark_with_its_cell_inside z, h, Bool.false_or, Bool.false_or,
    Bool.not_not]

/-- Unheld, every knock changes the side: of the first `n` knocks, `n` change it. -/
theorem unheld_every_knock_changes_the_side (a : Expr) (z : St modulator)
    (h : value (z.1 0) = false) (n : Nat) : sideChanges modulator 0 (knockIn a) z n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hown : value (((knockIn a)^[n] z).1 0) = false := by
      rw [knocks_leave_the_places_own_cell]
      exact h
    have hs : (knockIn a)^[n + 1] z = knockIn a ((knockIn a)^[n] z) :=
      Function.iterate_succ_apply' _ n z
    have hne : ¬ sideAt modulator.dims modulator.content 0 ((knockIn a)^[n + 1] z) =
        sideAt modulator.dims modulator.content 0 ((knockIn a)^[n] z) := by
      rw [hs, unheld_a_knock_turns_the_side_over a _ hown]
      cases sideAt modulator.dims modulator.content 0 ((knockIn a)^[n] z) <;> decide
    show sideChanges modulator 0 (knockIn a) z n +
      (if sideAt modulator.dims modulator.content 0 ((knockIn a)^[n + 1] z) =
        sideAt modulator.dims modulator.content 0 ((knockIn a)^[n] z) then 0 else 1) = n + 1
    rw [if_neg hne, ih]

/-- Held by its record, the side stays marked through any number of knocks. -/
theorem held_by_its_record_the_side_stays_marked_through_the_knocks (a : Expr) (z : St modulator)
    (h : value (z.1 0) = true) (n : Nat) :
    sideAt modulator.dims modulator.content 0 ((knockIn a)^[n] z) = true := by
  have hown : value (((knockIn a)^[n] z).1 0) = true := by
    rw [knocks_leave_the_places_own_cell]
    exact h
  show (value (((knockIn a)^[n] z).1 0) ||
    eval (cellReads modulator.dims ((knockIn a)^[n] z)) (modulator.content 0)) = true
  rw [hown, Bool.true_or]

/-- Held by its record, no knock changes the side. -/
theorem held_by_its_record_no_knock_changes_the_side (a : Expr) (z : St modulator)
    (h : value (z.1 0) = true) (n : Nat) : sideChanges modulator 0 (knockIn a) z n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : sideAt modulator.dims modulator.content 0 ((knockIn a)^[n + 1] z) =
        sideAt modulator.dims modulator.content 0 ((knockIn a)^[n] z) :=
      (held_by_its_record_the_side_stays_marked_through_the_knocks a z h (n + 1)).trans
        (held_by_its_record_the_side_stays_marked_through_the_knocks a z h n).symm
    show sideChanges modulator 0 (knockIn a) z n +
      (if sideAt modulator.dims modulator.content 0 ((knockIn a)^[n + 1] z) =
        sideAt modulator.dims modulator.content 0 ((knockIn a)^[n] z) then 0 else 1) = 0
    rw [if_pos he, ih]

/-- With the side's record kept, the side reads marked after any number of knocks, and the cell and the
ring read as that many of the archive's knocks from where they were: the turning runs on with no side
changed. -/
theorem with_the_sides_record_kept_the_side_stays_marked_and_the_ring_turns_on (p : Pr modulator)
    (hp : (0 : Fin (modulator.dims.1 + 1)) ∈ kept modulator p) (z : St modulator) (n : Nat) :
    sideAt modulator.dims modulator.content 0 ((knockIn cellIn)^[n] (runPr modulator p z)) = true ∧
      readsCell ((knockIn cellIn)^[n] (runPr modulator p z)) =
        APFPaper5.K1.SideAndRing.knock^[n] (readsCell z) := by
  have hown : value ((runPr modulator p z).1 0) = true :=
    APFMark.Listed.where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given
      modulator.dims p 0 hp (z.1 0)
  have hoff : ∀ l, (runPr modulator p z).2 l = z.2 l := fun l =>
    APFMark.Listed.a_protocol_changes_nothing_off_the_list modulator.dims p l (z.2 l)
  have hr : readsCell (runPr modulator p z) = readsCell z :=
    Prod.ext (congrArg value (hoff 0)) (funext fun k => congrArg value (hoff k.succ))
  refine ⟨held_by_its_record_the_side_stays_marked_through_the_knocks cellIn _ hown n, ?_⟩
  rw [knocks_given_the_cell_read_as_the_archives_knocks, hr]

/-- With the ring settled, the physical state is back after four knocks and not before. Under a held
side these four physical states are read alike by the one distinction of the context. -/
theorem with_the_ring_settled_the_physical_state_is_back_after_four_knocks_and_not_before
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    follows modulator ((knockIn cellIn)^[4] z) = follows modulator z ∧
      ∀ n, 0 < n → n < 4 → follows modulator ((knockIn cellIn)^[n] z) ≠ follows modulator z := by
  refine ⟨?_, fun n hn0 hn4 e => ?_⟩
  · have e := with_the_ring_settled_four_knocks_put_the_reading_back z hz
    refine (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell
      modulator _ _).mpr ⟨fun i => ?_, fun l => ?_⟩
    · have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi, knocks_leave_the_places_own_cell]
    · refine Fin.cases ?_ (fun k => ?_) l
      · exact congrArg Prod.fst e
      · exact congrFun (congrArg Prod.snd e) k
  · apply with_the_ring_settled_the_reading_is_not_back_before_four_knocks z hz n hn0 hn4
    obtain ⟨_, h2⟩ := (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell
      modulator _ _).mp e
    exact Prod.ext (h2 0) (funext fun k => h2 k.succ)

/-! ## Part 4. The ring given the side -/

/-- With the ring given the side, and unheld, a knock reads as the archive's knock. -/
theorem given_the_side_and_unheld_a_knock_reads_as_the_archives_knock (z : St modulator)
    (h : value (z.1 0) = false) :
    readsSide (knockIn sideIn z) = APFPaper5.K1.SideAndRing.knock (readsSide z) := by
  have hside := the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
    the_modulators_place_has_a_mark_with_its_cell_inside z
  have g1 : (runWire modulator.dims (feedBack modulator 0 0) z).1 0 = z.1 0 :=
    congrFun (the_feed_back_leaves_every_cell_of_a_place_as_drawn modulator 0 0 z) 0
  have f1 : value ((runWire modulator.dims (feedBack modulator 0 0) z).2 0) = !(value (z.2 0)) :=
    the_feed_back_of_a_mark_turns_the_cell_inside_it_over modulator 0 0
      the_modulators_place_has_a_mark_with_its_cell_inside z
  have f2 : (fun k : Fin 8 =>
      value ((runWire modulator.dims (feedBack modulator 0 0) z).2 k.succ)) =
      fun k : Fin 8 => value (z.2 k.succ) :=
    funext fun k => congrArg value
      (the_feed_back_leaves_every_other_cell_off_the_list_as_drawn modulator 0 0 z k.succ
        (Fin.succ_ne_zero k))
  have s3 := steps_of_the_ring_wire_read_as_the_archives_settling sideIn
    (value ((runWire modulator.dims (feedBack modulator 0 0) z).1 0) ||
      !(value ((runWire modulator.dims (feedBack modulator 0 0) z).2 0)))
    (runWire modulator.dims (feedBack modulator 0 0) z)
    (fun y h1 h2 => by
      show (value (y.1 0) || !(value (y.2 0))) = _
      rw [h1, h2]) 4
  rw [g1, f1, f2, h, Bool.false_or, Bool.not_not] at s3
  have hs1 : sideAt modulator.dims modulator.content 0 (knockIn sideIn z) =
      !(sideAt modulator.dims modulator.content 0 z) := unheld_a_knock_turns_the_side_over sideIn z h
  have hb : (!(sideAt modulator.dims modulator.content 0 z)) = value (z.2 0) := by
    rw [hside, h, Bool.false_or, Bool.not_not]
  show (sideAt modulator.dims modulator.content 0 (knockIn sideIn z),
      fun k : Fin 8 => value ((knockIn sideIn z).2 k.succ)) =
    (!(sideAt modulator.dims modulator.content 0 z),
      settle eightStep (!(sideAt modulator.dims modulator.content 0 z)) 4
        (fun k : Fin 8 => value (z.2 k.succ)))
  rw [hb]
  exact Prod.ext (hs1.trans hb) s3

/-- With the ring given the side, a side held by its record stills the ring: with the ring settled, a
knock changes nothing that the side and the ring read. -/
theorem given_the_side_and_held_a_knock_changes_nothing_the_side_and_ring_read (z : St modulator)
    (h : value (z.1 0) = true) (hz : APFPaper5.K1.SideAndRing.held (readsSide z)) :
    readsSide (knockIn sideIn z) = readsSide z := by
  have hs0 : sideAt modulator.dims modulator.content 0 z = true :=
    held_by_its_record_the_side_stays_marked_through_the_knocks sideIn z h 0
  have hs1 : sideAt modulator.dims modulator.content 0 (knockIn sideIn z) = true :=
    held_by_its_record_the_side_stays_marked_through_the_knocks sideIn z h 1
  have g1 : (runWire modulator.dims (feedBack modulator 0 0) z).1 0 = z.1 0 :=
    congrFun (the_feed_back_leaves_every_cell_of_a_place_as_drawn modulator 0 0 z) 0
  have f2 : (fun k : Fin 8 =>
      value ((runWire modulator.dims (feedBack modulator 0 0) z).2 k.succ)) =
      fun k : Fin 8 => value (z.2 k.succ) :=
    funext fun k => congrArg value
      (the_feed_back_leaves_every_other_cell_off_the_list_as_drawn modulator 0 0 z k.succ
        (Fin.succ_ne_zero k))
  have s3 := steps_of_the_ring_wire_read_as_the_archives_settling sideIn
    (value ((runWire modulator.dims (feedBack modulator 0 0) z).1 0) ||
      !(value ((runWire modulator.dims (feedBack modulator 0 0) z).2 0)))
    (runWire modulator.dims (feedBack modulator 0 0) z)
    (fun y h1 h2 => by
      show (value (y.1 0) || !(value (y.2 0))) = _
      rw [h1, h2]) 4
  rw [g1, f2, h, Bool.true_or] at s3
  have hz' : eightStep (sideAt modulator.dims modulator.content 0 z)
      (fun k : Fin 8 => value (z.2 k.succ)) = fun k : Fin 8 => value (z.2 k.succ) := hz
  rw [hs0] at hz'
  rw [APFPaper5.K1.while_the_input_stays_a_settled_ring_stays eightStep true _ hz' 4] at s3
  exact Prod.ext (hs1.trans hs0.symm) s3

end APFMark.Inside

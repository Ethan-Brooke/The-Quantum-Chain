/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_feed_back_of_a_mark_into_the_cell_inside_it_is_the_wave_unheld_the_side_turns_over_at_every_step_and_held_by_its_record_the_side_stays_while_the_wave_runs_on_unseen
title: In the world of marks with anything inside: every protocol is a wire; the feed-back of a mark into the cell inside it makes that cell read the wave; while the place's record is not kept the side turns over at every step; once it is kept the side stays marked and the wave runs on unseen; to hold the side against the feed-back takes its record; and no bill fixed by the physical state charges every step
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's "Yes" of 2026-11-26, 08:56 Pacific time, to this seat's question "Shall I bring the
 wires of pass 200 into this world next, so the feed-back the wave needs is a process in it and its
 record can be counted?" A direction. No ruling.
 CONSULTED FIRST. Thm_APFPaper5_K1_where_what_keeps_no_record_changes_nothing_recorded_to_hold_a_side_
 takes_a_record_exactly_when_some_perturbation_turns_it_over_... (pass 200): its theorem on the hinge is
 USED here, with the feed-back as the one perturbation. Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_
 the_wave_... (pass 187): the archive's `oscillator` is the wave here. Thm_APFMark_a_standing_mark_
 holds_a_side_... (pass 193): its theorem on a bill fixed by the state is USED. The theorem files of
 pass 203.
status: every theorem is said of SUPPLIED data, the world of Def_APFMark_TheWorldOfMarksWithAnything
 Inside with the wires of Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside. The
 feed-back is a supplied process. It is not a protocol and nothing here bills it. Nothing here is
 derived from the declared forms.
statement: PART 1. What is drawn on a state reads as the archive's evaluation; a cell drawn is that
 cell; every protocol is a wire. PART 2. The feed-back leaves every place's own cell and every other
 cell off the list as drawn, and after it its cell reads what was drawn at the place; the side fed back
 makes the cell read the side. PART 3, where a place has a mark with one cell inside. The side; the
 feed-back turns the cell over; the cell reads the wave; unheld, the side goes with the wave and every
 step changes it; held by its record, the side stays marked and no step changes it; after two steps the
 physical state is back and after one it is another. PART 4. To hold the side against the feed-back
 takes the place's record, and the protocol that keeps it holds it; the feed-back can change the side;
 a protocol that keeps no record can change none; no bill fixed by the physical state charges every
 step of the wave. PART 5. The two contexts on file have such a mark.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside
import Theorems.Thm_APFMark_inside_one_context_a_protocol_that_keeps_no_record_changes_no_side_a_drawing_inside_anothers_mark_turns_its_side_over_holding_takes_its_record_and_a_bare_nest_fails_B02s_second_sentence
import Theorems.Thm_APFMark_a_standing_mark_holds_a_side_against_every_run_of_steps_inside_it_a_step_acts_on_the_two_values_in_one_of_four_ways_and_a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns
import Theorems.Thm_APFPaper5_K1_where_what_keeps_no_record_changes_nothing_recorded_to_hold_a_side_takes_a_record_exactly_when_some_perturbation_turns_it_over_and_the_wave_needs_only_that_and_a_protocol_that_puts_back

set_option autoImplicit false
namespace APFMark.Inside

open LawsOfForm APFPaper1.Enforce
open APFMark.OnePlace (setBeside)
open APFMark.Places (Row Proc)

/-! ## Part 1. Wires -/

/-- What is drawn on a state reads as the archive's evaluation of the expression at what the cells
read. -/
theorem what_is_drawn_on_a_state_reads_as_the_archives_evaluation (dims : Nat × Nat)
    (z : APFMark.Listed.St dims) (e : Expr) :
    value (drawCell dims z e) = eval (cellReads dims z) e := by
  induction e with
  | blank => rfl
  | var n =>
    by_cases h : n < dims.1 + 1
    · have e1 : drawCell dims z (.var n) = z.1 ⟨n, h⟩ := dif_pos h
      have e2 : cellReads dims z n = value (z.1 ⟨n, h⟩) := dif_pos h
      exact (congrArg value e1).trans e2.symm
    · by_cases h' : n - (dims.1 + 1) < dims.2 + 1
      · have e1 : drawCell dims z (.var n) = z.2 ⟨n - (dims.1 + 1), h'⟩ :=
          (dif_neg h).trans (dif_pos h')
        have e2 : cellReads dims z n = value (z.2 ⟨n - (dims.1 + 1), h'⟩) :=
          (dif_neg h).trans (dif_pos h')
        exact (congrArg value e1).trans e2.symm
      · have e1 : drawCell dims z (.var n) = Form.blank := (dif_neg h).trans (dif_neg h')
        have e2 : cellReads dims z n = false := (dif_neg h).trans (dif_neg h')
        exact (congrArg value e1).trans e2.symm
  | cross a ih =>
    show (!(value (drawCell dims z a))) = !(eval (cellReads dims z) a)
    rw [ih]
  | beside a b iha ihb =>
    show (value (drawCell dims z a) || value (drawCell dims z b)) =
      (eval (cellReads dims z) a || eval (cellReads dims z) b)
    rw [iha, ihb]

/-- A place's own cell, drawn, is that cell. -/
theorem a_listed_cell_drawn_is_that_cell (dims : Nat × Nat) (z : APFMark.Listed.St dims)
    (i : Fin (dims.1 + 1)) : drawCell dims z (.var i.val) = z.1 i :=
  dif_pos i.isLt

/-- A cell off the list, drawn, is that cell. -/
theorem a_cell_off_the_list_drawn_is_that_cell (dims : Nat × Nat) (z : APFMark.Listed.St dims)
    (l : Fin (dims.2 + 1)) : drawCell dims z (.var (dims.1 + 1 + l.val)) = z.2 l := by
  have h1 : ¬ dims.1 + 1 + l.val < dims.1 + 1 := by omega
  have h2 : dims.1 + 1 + l.val - (dims.1 + 1) < dims.2 + 1 := by
    have := l.isLt
    omega
  have e : drawCell dims z (.var (dims.1 + 1 + l.val)) =
      z.2 ⟨dims.1 + 1 + l.val - (dims.1 + 1), h2⟩ := (dif_neg h1).trans (dif_pos h2)
  rw [e]
  exact congrArg z.2 (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- What a cell off the list reads. -/
theorem what_a_cell_off_the_list_reads (dims : Nat × Nat) (z : APFMark.Listed.St dims)
    (l : Fin (dims.2 + 1)) : cellReads dims z (dims.1 + 1 + l.val) = value (z.2 l) :=
  (what_is_drawn_on_a_state_reads_as_the_archives_evaluation dims z
    (.var (dims.1 + 1 + l.val))).symm.trans
    (congrArg value (a_cell_off_the_list_drawn_is_that_cell dims z l))

/-- An arrangement written as an expression is drawn as itself. -/
theorem an_arrangement_written_as_an_expression_is_drawn_as_itself (dims : Nat × Nat)
    (z : APFMark.Listed.St dims) (a : Form) : drawCell dims z (embed a) = a := by
  induction a with
  | blank => rfl
  | cross a ih =>
    show Form.cross (drawCell dims z (embed a)) = Form.cross a
    rw [ih]
  | beside a b iha ihb =>
    show Form.beside (drawCell dims z (embed a)) (drawCell dims z (embed b)) = Form.beside a b
    rw [iha, ihb]

/-- Every protocol is a wire: the wire of a row, run on a state, makes the state the protocol of that
row makes. -/
theorem every_protocol_is_a_wire (g : Ctx) (a : Row g.dims.1) (z : St g) :
    runWire g.dims (prWire g.dims a) z = runPr g (pOf g a) z :=
  Prod.ext
    (funext fun i => congrArg₂ Form.beside
      (an_arrangement_written_as_an_expression_is_drawn_as_itself g.dims z (a i))
      (a_listed_cell_drawn_is_that_cell g.dims z i))
    (funext fun j => a_cell_off_the_list_drawn_is_that_cell g.dims z j)

/-! ## Part 2. The feed-back -/

/-- The feed-back leaves every place's own cell as drawn. It leaves no mark at any place. -/
theorem the_feed_back_leaves_every_cell_of_a_place_as_drawn (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (z : St g) : (runWire g.dims (feedBack g i j) z).1 = z.1 :=
  funext fun k => a_listed_cell_drawn_is_that_cell g.dims z k

/-- The feed-back redraws its cell as what else is drawn at the place. -/
theorem the_feed_back_redraws_its_cell_as_what_is_drawn_at_the_place (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (z : St g) :
    (runWire g.dims (feedBack g i j) z).2 j = drawCell g.dims z (g.content i) := by
  show drawCell g.dims z (if j = j then g.content i else .var (g.dims.1 + 1 + j.val)) = _
  rw [if_pos rfl]

/-- The feed-back leaves every other cell off the list as drawn. -/
theorem the_feed_back_leaves_every_other_cell_off_the_list_as_drawn (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (z : St g) (l : Fin (g.dims.2 + 1))
    (hl : l ≠ j) : (runWire g.dims (feedBack g i j) z).2 l = z.2 l := by
  show drawCell g.dims z (if l = j then g.content i else .var (g.dims.1 + 1 + l.val)) = _
  rw [if_neg hl]
  exact a_cell_off_the_list_drawn_is_that_cell g.dims z l

/-- After the feed-back its cell reads what was drawn at the place. -/
theorem after_the_feed_back_its_cell_reads_what_was_drawn_at_the_place (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (z : St g) :
    value ((runWire g.dims (feedBack g i j) z).2 j) = eval (cellReads g.dims z) (g.content i) :=
  (congrArg value (the_feed_back_redraws_its_cell_as_what_is_drawn_at_the_place g i j z)).trans
    (what_is_drawn_on_a_state_reads_as_the_archives_evaluation g.dims z (g.content i))

/-- Where the side is fed back, and not what else is drawn at the place, the cell reads the side. -/
theorem after_the_side_is_fed_back_its_cell_reads_the_side (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (z : St g) :
    value ((runWire g.dims (feedSide g i j) z).2 j) = sideAt g.dims g.content i z := by
  have e : (runWire g.dims (feedSide g i j) z).2 j =
      drawCell g.dims z (.beside (.var i.val) (g.content i)) := by
    show drawCell g.dims z (if j = j then .beside (.var i.val) (g.content i)
      else .var (g.dims.1 + 1 + j.val)) = _
    rw [if_pos rfl]
  have ec : cellReads g.dims z i.val = value (z.1 i) := dif_pos i.isLt
  rw [e, what_is_drawn_on_a_state_reads_as_the_archives_evaluation]
  show (cellReads g.dims z i.val || eval (cellReads g.dims z) (g.content i)) =
    (value (z.1 i) || eval (cellReads g.dims z) (g.content i))
  rw [ec]

/-! ## Part 3. Where a place has a mark with one cell inside -/

/-- The side of a place that has drawn at it a mark with one cell off the list inside: marked when its
own cell is marked or that cell is not. -/
theorem the_side_of_a_place_with_a_mark_that_has_one_cell_inside (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (z : St g) :
    sideAt g.dims g.content i z = (value (z.1 i) || !(value (z.2 j))) := by
  have e : eval (cellReads g.dims z) (g.content i) = !(value (z.2 j)) := by
    rw [hc]
    show (!(cellReads g.dims z (g.dims.1 + 1 + j.val))) = !(value (z.2 j))
    rw [what_a_cell_off_the_list_reads]
  show (value (z.1 i) || eval (cellReads g.dims z) (g.content i)) = _
  rw [e]

/-- The feed-back of a mark turns the cell inside it over. -/
theorem the_feed_back_of_a_mark_turns_the_cell_inside_it_over (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val)))
    (z : St g) : value ((runWire g.dims (feedBack g i j) z).2 j) = !(value (z.2 j)) := by
  rw [after_the_feed_back_its_cell_reads_what_was_drawn_at_the_place, hc]
  show (!(cellReads g.dims z (g.dims.1 + 1 + j.val))) = !(value (z.2 j))
  rw [what_a_cell_off_the_list_reads]

/-- Any number of steps of the feed-back leave every place's own cell as drawn. -/
theorem any_number_of_steps_of_the_feed_back_leave_every_cell_of_a_place (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (n : Nat) (z : St g) :
    ((runWire g.dims (feedBack g i j))^[n] z).1 = z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : (runWire g.dims (feedBack g i j))^[n + 1] z =
        runWire g.dims (feedBack g i j) ((runWire g.dims (feedBack g i j))^[n] z) :=
      Function.iterate_succ_apply' _ n z
    rw [hs, the_feed_back_leaves_every_cell_of_a_place_as_drawn, ih]

/-- The wave from the other end is the wave turned over. -/
theorem the_wave_from_the_other_end_is_the_wave_turned_over (b : Bool) (n : Nat) :
    oscillator (!b) n = !(oscillator b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (!(oscillator (!b) n)) = !(!(oscillator b n))
    rw [ih]

/-- The cell inside the mark reads the wave: after `n` steps of the feed-back it reads the archive's
oscillator at `n`, from what it read at the start. -/
theorem the_cell_inside_the_mark_reads_the_wave (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val)))
    (n : Nat) (z : St g) :
    value (((runWire g.dims (feedBack g i j))^[n] z).2 j) = oscillator (value (z.2 j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : (runWire g.dims (feedBack g i j))^[n + 1] z =
        runWire g.dims (feedBack g i j) ((runWire g.dims (feedBack g i j))^[n] z) :=
      Function.iterate_succ_apply' _ n z
    exact (congrArg (fun y : St g => value (y.2 j)) hs).trans
      ((the_feed_back_of_a_mark_turns_the_cell_inside_it_over g i j hc _).trans
        (congrArg (fun b => !b) ih))

/-- Unheld, the side goes with the wave: while the place's own cell is unmarked, after `n` steps of the
feed-back the side reads the oscillator at `n`, from what it read at the start. -/
theorem unheld_the_side_goes_with_the_wave (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val)))
    (z : St g) (h : value (z.1 i) = false) (n : Nat) :
    sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) =
      oscillator (sideAt g.dims g.content i z) n := by
  have hown : value (((runWire g.dims (feedBack g i j))^[n] z).1 i) = false := by
    rw [any_number_of_steps_of_the_feed_back_leave_every_cell_of_a_place]
    exact h
  have h1 := the_side_of_a_place_with_a_mark_that_has_one_cell_inside g i j hc
    ((runWire g.dims (feedBack g i j))^[n] z)
  have h2 := the_side_of_a_place_with_a_mark_that_has_one_cell_inside g i j hc z
  rw [h1, h2, hown, h, the_cell_inside_the_mark_reads_the_wave g i j hc, Bool.false_or,
    Bool.false_or, the_wave_from_the_other_end_is_the_wave_turned_over]

/-- Unheld, one step of the feed-back turns the side over. -/
theorem unheld_the_feed_back_turns_the_side_over (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val)))
    (z : St g) (h : value (z.1 i) = false) :
    sideAt g.dims g.content i (runWire g.dims (feedBack g i j) z) =
      !(sideAt g.dims g.content i z) :=
  unheld_the_side_goes_with_the_wave g i j hc z h 1

/-- Unheld, every step of the feed-back changes the side: of the first `n` steps, `n` change it. -/
theorem unheld_every_step_of_the_feed_back_changes_the_side (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val)))
    (z : St g) (h : value (z.1 i) = false) (n : Nat) :
    sideChanges g i (runWire g.dims (feedBack g i j)) z n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : ¬ sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n + 1] z) =
        sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) := by
      rw [unheld_the_side_goes_with_the_wave g i j hc z h (n + 1),
        unheld_the_side_goes_with_the_wave g i j hc z h n]
      show ¬ (!(oscillator (sideAt g.dims g.content i z) n)) =
        oscillator (sideAt g.dims g.content i z) n
      cases oscillator (sideAt g.dims g.content i z) n <;> decide
    show sideChanges g i (runWire g.dims (feedBack g i j)) z n +
      (if sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n + 1] z) =
        sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) then 0 else 1) = n + 1
    rw [if_neg hne, ih]

/-- Held by its record, the side stays marked through any number of steps of the feed-back. This needs
nothing of what is drawn at the place. -/
theorem held_by_its_record_the_side_stays_marked_through_the_feed_back (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (z : St g) (h : value (z.1 i) = true)
    (n : Nat) : sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) = true := by
  have hown : value (((runWire g.dims (feedBack g i j))^[n] z).1 i) = true := by
    rw [any_number_of_steps_of_the_feed_back_leave_every_cell_of_a_place]
    exact h
  show (value (((runWire g.dims (feedBack g i j))^[n] z).1 i) ||
    eval (cellReads g.dims ((runWire g.dims (feedBack g i j))^[n] z)) (g.content i)) = true
  rw [hown, Bool.true_or]

/-- Held by its record, no step of the feed-back changes the side. -/
theorem held_by_its_record_no_step_of_the_feed_back_changes_the_side (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (z : St g) (h : value (z.1 i) = true)
    (n : Nat) : sideChanges g i (runWire g.dims (feedBack g i j)) z n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n + 1] z) =
        sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) :=
      (held_by_its_record_the_side_stays_marked_through_the_feed_back g i j z h (n + 1)).trans
        (held_by_its_record_the_side_stays_marked_through_the_feed_back g i j z h n).symm
    show sideChanges g i (runWire g.dims (feedBack g i j)) z n +
      (if sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n + 1] z) =
        sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) then 0 else 1) = 0
    rw [if_pos he, ih]

/-- Held or not, the wave runs on: under a side held by its record the cell inside the mark still reads
the wave, and the side reads marked at every step. -/
theorem under_a_side_held_by_its_record_the_wave_runs_on_unseen (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (z : St g)
    (h : value (z.1 i) = true) (n : Nat) :
    sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) = true ∧
      value (((runWire g.dims (feedBack g i j))^[n] z).2 j) = oscillator (value (z.2 j)) n :=
  ⟨held_by_its_record_the_side_stays_marked_through_the_feed_back g i j z h n,
    the_cell_inside_the_mark_reads_the_wave g i j hc n z⟩

/-- After one step of the feed-back the physical state is another. -/
theorem after_one_step_of_the_feed_back_the_physical_state_is_another (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (z : St g) :
    follows g (runWire g.dims (feedBack g i j) z) ≠ follows g z := by
  intro e
  have h := ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell g
    _ _).mp e).2 j
  rw [the_feed_back_of_a_mark_turns_the_cell_inside_it_over g i j hc] at h
  revert h
  cases value (z.2 j) <;> decide

/-- After two steps of the feed-back the physical state is back. -/
theorem after_two_steps_of_the_feed_back_the_physical_state_is_back (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (z : St g) :
    follows g (runWire g.dims (feedBack g i j) (runWire g.dims (feedBack g i j) z)) =
      follows g z := by
  refine (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell g
    _ _).mpr ⟨fun k => ?_, fun l => ?_⟩
  · rw [the_feed_back_leaves_every_cell_of_a_place_as_drawn,
      the_feed_back_leaves_every_cell_of_a_place_as_drawn]
  · by_cases hl : l = j
    · rw [hl, the_feed_back_of_a_mark_turns_the_cell_inside_it_over g i j hc,
        the_feed_back_of_a_mark_turns_the_cell_inside_it_over g i j hc, Bool.not_not]
    · rw [the_feed_back_leaves_every_other_cell_off_the_list_as_drawn g i j _ l hl,
        the_feed_back_leaves_every_other_cell_off_the_list_as_drawn g i j _ l hl]

/-! ## Part 4. Holding against the feed-back, and its record -/

/-- A protocol that does not keep a place's record leaves the side of its mark as it finds it. -/
theorem a_protocol_that_does_not_keep_a_places_record_leaves_the_side_of_its_mark (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (p : Pr g)
    (h : i ∉ kept g p) (y : St g) :
    sideAt g.dims g.content i (runPr g p y) = sideAt g.dims g.content i y := by
  have e1 : value ((runPr g p y).1 i) = value (y.1 i) :=
    APFMark.Listed.where_a_protocol_keeps_no_record_it_changes_no_value g.dims p i h (y.1 i)
  have e2 : (runPr g p y).2 j = y.2 j :=
    APFMark.Listed.a_protocol_changes_nothing_off_the_list g.dims p j (y.2 j)
  rw [the_side_of_a_place_with_a_mark_that_has_one_cell_inside g i j hc,
    the_side_of_a_place_with_a_mark_that_has_one_cell_inside g i j hc, e1, e2]

/-- To hold the side against the feed-back takes the place's record. The hinge of pass 200, with the
feed-back as the one perturbation: it turns the side over at a state where the side reads marked. -/
theorem to_hold_the_side_against_the_feed_back_takes_the_places_record (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) :
    ∀ p : Pr g, MaintainsAgainst ({runWire g.dims (feedBack g i j)} : Set (St g → St g))
      (fun x => sideAt g.dims g.content i x = true) (sideAt g.dims g.content i)
      (fun t x => runPr g p (t x)) → i ∈ kept g p := by
  have hx0 : sideAt g.dims g.content i ((fun _ => Form.blank, fun _ => Form.blank) : St g) =
      true := the_side_of_a_place_with_a_mark_that_has_one_cell_inside g i j hc _
  refine APFPaper5.K1.to_hold_a_side_that_a_perturbation_can_turn_over_takes_a_record
    ({runWire g.dims (feedBack g i j)} : Set (St g → St g))
    (fun x => sideAt g.dims g.content i x = true) (sideAt g.dims g.content i)
    (fun (p : Pr g) t x => runPr g p (t x)) (fun p => i ∈ kept g p)
    (fun p hp t x =>
      a_protocol_that_does_not_keep_a_places_record_leaves_the_side_of_its_mark g i j hc p hp (t x))
    ⟨runWire g.dims (feedBack g i j), Set.mem_singleton _,
      ((fun _ => Form.blank, fun _ => Form.blank) : St g), hx0, ?_⟩
  rw [unheld_the_feed_back_turns_the_side_over g i j hc _ rfl, hx0]
  decide

/-- The protocol that keeps the place's record holds its side against the feed-back, and against every
other way of redrawing the state. -/
theorem a_protocol_that_keeps_the_places_record_holds_its_side_against_the_feed_back (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (p : Pr g) (h : i ∈ kept g p) :
    MaintainsAgainst ({runWire g.dims (feedBack g i j)} : Set (St g → St g))
      (fun x => sideAt g.dims g.content i x = true) (sideAt g.dims g.content i)
      (fun t x => runPr g p (t x)) := by
  intro t _ x hx
  exact (where_a_protocol_keeps_the_record_of_a_place_its_side_is_marked_whatever_is_inside g p i
    h (t x)).trans hx.symm

/-- The feed-back can change the side of the place: by the typing of pass 200 it has that one side
among what it can change. -/
theorem the_feed_back_can_change_the_side_of_the_place (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) :
    i ∈ canChangeSide g (runWire g.dims (feedBack g i j)) := by
  have hx0 : sideAt g.dims g.content i ((fun _ => Form.blank, fun _ => Form.blank) : St g) =
      true := the_side_of_a_place_with_a_mark_that_has_one_cell_inside g i j hc _
  refine ⟨((fun _ => Form.blank, fun _ => Form.blank) : St g), ?_⟩
  rw [unheld_the_feed_back_turns_the_side_over g i j hc _ rfl, hx0]
  decide

/-- A protocol that keeps no record can change no side. -/
theorem a_protocol_that_keeps_no_record_can_change_no_side (g : Ctx) (p : Pr g)
    (h : kept g p = ∅) : canChangeSide g (runPr g p) = ∅ := by
  ext i
  constructor
  · rintro ⟨z, hz⟩
    exact absurd (a_protocol_that_keeps_no_record_changes_no_side g p h z i) hz
  · intro hi
    exact absurd hi (Set.notMem_empty i)

/-- No bill fixed by the physical state charges every step of the wave: the physical state is back
after two steps. A charge for each step is a charge on the process and not on where it is. -/
theorem no_bill_fixed_by_the_physical_state_charges_every_step_of_the_wave (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (z : St g)
    (bill : (Pc g → Prop) → Int) :
    ¬ ∀ k, k < 2 → bill (follows g ((runWire g.dims (feedBack g i j))^[k] z)) + 1 ≤
      bill (follows g ((runWire g.dims (feedBack g i j))^[k + 1] z)) := by
  intro hch
  have h0 := APFMark.a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns bill
    (fun k => follows g ((runWire g.dims (feedBack g i j))^[k] z)) 2 hch
    (after_two_steps_of_the_feed_back_the_physical_state_is_back g i j hc z)
  exact absurd h0 (by decide)

/-! ## Part 5. The two contexts on file -/

/-- The context of one place has drawn at it a mark with its one cell off the list inside. -/
theorem the_one_place_has_a_mark_with_its_cell_inside :
    oneMark.content 0 =
      Expr.cross (Expr.var (oneMark.dims.1 + 1 + (0 : Fin (oneMark.dims.2 + 1)).val)) := rfl

/-- So has the place of the modulator's context. -/
theorem the_modulators_place_has_a_mark_with_its_cell_inside :
    modulator.content 0 =
      Expr.cross (Expr.var (modulator.dims.1 + 1 + (0 : Fin (modulator.dims.2 + 1)).val)) := rfl

end APFMark.Inside

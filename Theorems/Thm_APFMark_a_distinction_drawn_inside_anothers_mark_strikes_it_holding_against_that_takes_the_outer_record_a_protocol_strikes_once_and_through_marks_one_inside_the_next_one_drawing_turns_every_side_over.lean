/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_a_distinction_drawn_inside_anothers_mark_strikes_it_holding_against_that_takes_the_outer_record_a_protocol_strikes_once_and_through_marks_one_inside_the_next_one_drawing_turns_every_side_over
title: Two contexts of one place, the place of the second drawn inside the arrangement of the first: a drawing inside acts on the side outside in one of three ways (it marks it, it strikes it, or it does nothing); it strikes exactly when the arrangement between them reads the other way, of which the first case is the mark itself; to hold its side against that the outer protocol must keep its record; each keeps one record; a protocol strikes once; and through marks one inside the next, one drawing at the innermost place turns every side over
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 08:11 Pacific time ("Yes, let’s continue to build this out -
 save it all to Google Drive."), given to this seat's question "Shall I next let the strike come from a
 second context that shares a place with the first, so a perturbation is something in the world and not
 supplied?" A direction. No ruling.
 CONSULTED FIRST. Def_APFMark_TheWorldOfOnePlace and Thm_APFMark_the_world_of_one_place_meets_the_
 declared_forms_... (this seat's, pass 196): there, what can follow a state is an arrangement with a
 hole that comes out marked when the state is put in it. Thm_APFMark_a_standing_mark_holds_a_side_...
 (pass 193): an arrangement with a hole acts on the two values in one of four ways. Thm_APFMark_a_
 step_with_no_mark_... (pass 191): what a hole makes of an arrangement goes by its value. Thm_APFPaper5_
 K1_the_two_ends_of_a_mark_make_the_wave_... (pass 187): the wave is read going out through marks one
 inside the next. FOUNDATION_INPUTS revision 2026-11-20.2 as read at pass 200.
status: every theorem is said of SUPPLIED data: Spencer-Brown's arrangements, the world of one place of
 pass 196, and the supposition that the place of one context is drawn inside the arrangement at the
 place of another. That supposition is this seat's and is not ruled; no input speaks of it. Each of the
 two contexts, taken alone, is the world of one place, which meets the declared forms; the PAIR was not
 built as one world of two contexts and the forms were NOT run on it. Nothing here follows from the
 declared forms.
statement: PART 1. A process can follow a state exactly when the arrangement it makes of it is marked: a
 context drawn around a place is a process in that place's profile. PART 2. A drawing inside acts on
 the side outside in one of three ways; each is the way of some arrangement; drawing takes out of the
 profile exactly the processes that read the other way, and brings in exactly those that read the same
 way; a mark with nothing inside is marked and a mark drawn inside it cancels it. PART 3. The protocol
 of an arrangement keeps a record exactly when the arrangement is marked; with its record kept the
 outer protocol holds its side whatever is drawn inside; to hold its side against a drawing inside its
 mark it must keep its record; before anything is drawn inside, the side is held with no record; the
 outer answer changes what is around the inner place and not the place. PART 4. The one who draws and
 the one who answers keep one record each; where the arrangement between them reads the same way, one
 record holds both sides. PART 5. Once a place is marked, nothing a protocol draws there changes any
 side outside; through marks one inside the next the sides alternate; a drawing at the innermost place
 turns every side over.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFMark_the_world_of_one_place_meets_the_declared_forms_with_the_one_minimum_said_of_what_is_kept_and_where_a_form_fails_in_it
import Theorems.Thm_APFMark_a_standing_mark_holds_a_side_against_every_run_of_steps_inside_it_a_step_acts_on_the_two_values_in_one_of_four_ways_and_a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFMark.OnePlace

open LawsOfForm

/-! ## Part 1. A context drawn around a place is a process that can follow -/

/-- A process can follow a state exactly when the arrangement it makes of the state is marked. So an
arrangement drawn around a place, with its own side read, is a process in that place's profile exactly
when its side is marked. -/
theorem a_process_can_follow_a_state_exactly_when_the_arrangement_it_makes_is_marked (g : Unit)
    (x : Form) (h : Hole) : follows g x h ↔ value (fill h x) = true := Iff.rfl

/-! ## Part 2. How a drawing inside acts on the side outside -/

/-- A drawing inside acts on the side outside in one of three ways: it marks it, it leaves it
unmarked, or it does nothing to it. From pass 193's four ways. -/
theorem a_drawing_inside_acts_on_the_side_outside_in_one_of_three_ways (h : Hole) :
    (∀ a x : Form, value a = true → value (fill h (Form.beside a x)) = true) ∨
      (∀ a x : Form, value a = true → value (fill h (Form.beside a x)) = false) ∨
      (∀ a x : Form, value (fill h (Form.beside a x)) = value (fill h x)) := by
  rcases APFMark.a_hole_acts_on_the_two_values_in_one_of_four_ways h with k | k | k | k
  · left
    intro a x ha
    rw [k]
    show (value a || value x) = true
    rw [ha]
    rfl
  · right
    left
    intro a x ha
    rw [k]
    show (!(value a || value x)) = false
    rw [ha]
    rfl
  · right
    right
    intro a x
    rw [k, k]
  · right
    right
    intro a x
    rw [k, k]

/-- Each of the three ways is the way of some arrangement: no arrangement at all, the mark, and a
standing mark set beside. -/
theorem each_of_the_three_ways_is_the_way_of_some_arrangement :
    (∀ a x : Form, value a = true → value (fill Hole.here (Form.beside a x)) = true) ∧
      (∀ a x : Form, value a = true →
        value (fill (Hole.under Hole.here) (Form.beside a x)) = false) ∧
      (∀ a x : Form, value (fill (setBeside marked) (Form.beside a x)) =
        value (fill (setBeside marked) x)) := by
  refine ⟨fun a x ha => ?_, fun a x ha => ?_, fun _ _ => rfl⟩
  · show (value a || value x) = true
    rw [ha]
    rfl
  · show (!(value a || value x)) = false
    rw [ha]
    rfl

/-- An arrangement with a hole takes an unmarked filling to marked and a marked filling to unmarked
exactly when it reads the other way. -/
theorem a_hole_that_marks_the_unmarked_and_unmarks_the_marked_reads_the_other_way (h : Hole)
    (u w : Form) (hu : value u = false) (hw : value w = true) :
    (value (fill h u) = true ∧ value (fill h w) = false) ↔
      ∀ y, value (fill h y) = !(value y) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases APFMark.a_hole_acts_on_the_two_values_in_one_of_four_ways h with k | k | k | k
    · rw [k, hu] at h1
      exact absurd h1 (by decide)
    · exact k
    · rw [k] at h2
      exact absurd h2 (by decide)
    · rw [k] at h1
      exact absurd h1 (by decide)
  · intro k
    refine ⟨?_, ?_⟩
    · rw [k, hu]
      rfl
    · rw [k, hw]
      rfl

/-- An arrangement with a hole takes an unmarked filling to unmarked and a marked filling to marked
exactly when it reads the same way. -/
theorem a_hole_that_leaves_both_as_they_are_reads_the_same_way (h : Hole) (u w : Form)
    (hu : value u = false) (hw : value w = true) :
    (value (fill h u) = false ∧ value (fill h w) = true) ↔ ∀ y, value (fill h y) = value y := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases APFMark.a_hole_acts_on_the_two_values_in_one_of_four_ways h with k | k | k | k
    · exact k
    · rw [k, hu] at h1
      exact absurd h1 (by decide)
    · rw [k] at h1
      exact absurd h1 (by decide)
    · rw [k] at h2
      exact absurd h2 (by decide)
  · intro k
    exact ⟨by rw [k, hu], by rw [k, hw]⟩

/-- Drawing a distinction takes out of the profile exactly the processes that read the other way:
those are the contexts around it whose sides the drawing turns over. -/
theorem drawing_takes_out_of_the_profile_exactly_the_processes_that_read_the_other_way
    (a x : Form) (ha : value a = true) (hx : value x = false) (h : Hole) :
    (follows () x h ∧ ¬ follows () (Form.beside a x) h) ↔ ∀ y, value (fill h y) = !(value y) := by
  have hw : value (Form.beside a x) = true := by
    show (value a || value x) = true
    rw [ha]
    rfl
  have e := a_hole_that_marks_the_unmarked_and_unmarks_the_marked_reads_the_other_way h x
    (Form.beside a x) hx hw
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : value (fill h (Form.beside a x)) = false := by
      cases hv : value (fill h (Form.beside a x))
      · rfl
      · exact absurd hv h2
    exact e.mp ⟨h1, h2'⟩
  · intro k
    obtain ⟨h1, h2⟩ := e.mpr k
    refine ⟨h1, fun h3 => ?_⟩
    have h3' : value (fill h (Form.beside a x)) = true := h3
    rw [h2] at h3'
    exact absurd h3' (by decide)

/-- Drawing a distinction brings into the profile exactly the processes that read the same way. -/
theorem drawing_brings_into_the_profile_exactly_the_processes_that_read_the_same_way
    (a x : Form) (ha : value a = true) (hx : value x = false) (h : Hole) :
    (¬ follows () x h ∧ follows () (Form.beside a x) h) ↔ ∀ y, value (fill h y) = value y := by
  have hw : value (Form.beside a x) = true := by
    show (value a || value x) = true
    rw [ha]
    rfl
  have e := a_hole_that_leaves_both_as_they_are_reads_the_same_way h x (Form.beside a x) hx hw
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : value (fill h x) = false := by
      cases hv : value (fill h x)
      · rfl
      · exact absurd hv h1
    exact e.mp ⟨h1', h2⟩
  · intro k
    obtain ⟨h1, h2⟩ := e.mpr k
    refine ⟨fun h3 => ?_, h2⟩
    have h3' : value (fill h x) = true := h3
    rw [h1] at h3'
    exact absurd h3' (by decide)

/-- The first case of a strike is Spencer-Brown's mark: a mark with nothing inside is marked, and a
mark drawn inside it cancels it. -/
theorem a_mark_with_nothing_inside_is_marked_and_a_mark_drawn_inside_it_cancels_it :
    value (Form.cross Form.blank) = true ∧
      ∀ a x : Form, value a = true → value (Form.cross (Form.beside a x)) = false := by
  refine ⟨rfl, fun a x ha => ?_⟩
  show (!(value a || value x)) = false
  rw [ha]
  rfl

/-! ## Part 3. Holding a side against a drawing inside -/

/-- The protocol of an arrangement keeps a record exactly when the arrangement is marked. -/
theorem the_protocol_of_an_arrangement_keeps_a_record_exactly_when_the_arrangement_is_marked
    (b : Form) : kept () (pOf () b) = {()} ↔ value b = true := by
  rw [what_a_protocol_keeps]
  constructor
  · intro h
    by_contra hb
    rw [if_neg hb] at h
    exact absurd h.symm (Finset.singleton_ne_empty ())
  · intro hb
    rw [if_pos hb]

/-- With its record kept, the outer protocol holds its side whatever is drawn inside. -/
theorem with_its_record_kept_the_outer_protocol_holds_its_side_whatever_is_drawn_inside (h : Hole)
    (b : Form) (hk : kept () (pOf () b) = {()}) (y : Form) :
    value (fill (pOf () b).val (fill h y)) = true := by
  have hb := (the_protocol_of_an_arrangement_keeps_a_record_exactly_when_the_arrangement_is_marked
    b).mp hk
  show (value b || value (fill h y)) = true
  rw [hb]
  rfl

/-- To hold its side against a drawing inside its mark, the outer protocol must keep its record. The
hypothesis of pass 184, with the perturbation a drawing in another context. -/
theorem to_hold_its_side_against_a_drawing_inside_its_mark_the_outer_protocol_must_keep_its_record
    (h : Hole) (hneg : ∀ y, value (fill h y) = !(value y)) (b a x : Form) (ha : value a = true)
    (hold : value (fill (pOf () b).val (fill h (Form.beside a x))) = true) :
    kept () (pOf () b) = {()} := by
  apply (the_protocol_of_an_arrangement_keeps_a_record_exactly_when_the_arrangement_is_marked b).mpr
  have e : value (fill h (Form.beside a x)) = false := by
    rw [hneg]
    show (!(value a || value x)) = false
    rw [ha]
    rfl
  have hold' : (value b || value (fill h (Form.beside a x))) = true := hold
  rw [e, Bool.or_false] at hold'
  exact hold'

/-- Before anything is drawn inside, the outer side is held with no record: the protocol that sets
nothing beside keeps none, and the side is marked. -/
theorem before_anything_is_drawn_inside_the_outer_side_is_held_with_no_record (h : Hole)
    (hneg : ∀ y, value (fill h y) = !(value y)) :
    value (fill (pOf () Form.blank).val (fill h Form.blank)) = true ∧
      kept () (pOf () Form.blank) = ∅ := by
  refine ⟨?_, ?_⟩
  · show (value Form.blank || value (fill h Form.blank)) = true
    rw [hneg]
    rfl
  · rw [what_a_protocol_keeps]
    rfl

/-- The outer answer changes what is around the inner place and not the inner place. -/
theorem the_outer_answer_changes_what_is_around_the_inner_place_and_not_the_place (h : Hole)
    (b y : Form) : fill (pOf () b).val (fill h y) = fill (Hole.after b h) y := rfl

/-! ## Part 4. What it costs -/

/-- The one who draws inside and the one who answers outside keep one record each, and each bills
one. -/
theorem the_one_who_draws_and_the_one_who_answers_keep_one_record_each (a b : Form)
    (ha : value a = true) (hb : value b = true) :
    (kept () (pOf () a)).card = 1 ∧ (kept () (pOf () b)).card = 1 ∧
      ((calibration () (wholeRes () (pOf () a)) : NNReal) : ℝ) = 1 ∧
      ((calibration () (wholeRes () (pOf () b)) : NNReal) : ℝ) = 1 := by
  have ka := (the_protocol_of_an_arrangement_keeps_a_record_exactly_when_the_arrangement_is_marked
    a).mpr ha
  have kb := (the_protocol_of_an_arrangement_keeps_a_record_exactly_when_the_arrangement_is_marked
    b).mpr hb
  refine ⟨by rw [ka]; rfl, by rw [kb]; rfl, ?_, ?_⟩
  · rw [the_bill_is_the_number_of_records_kept, ka]
    norm_num
  · rw [the_bill_is_the_number_of_records_kept, kb]
    norm_num

/-- Where the arrangement between them reads the same way, one record holds both sides: the inner
mark marks the outer side, and the outer protocol keeps no record. -/
theorem where_the_arrangement_between_reads_the_same_way_one_record_holds_both_sides (h : Hole)
    (hid : ∀ y, value (fill h y) = value y) (a x : Form) (ha : value a = true) :
    value (Form.beside a x) = true ∧
      value (fill (pOf () Form.blank).val (fill h (Form.beside a x))) = true ∧
      kept () (pOf () Form.blank) = ∅ := by
  have hw : value (Form.beside a x) = true := by
    show (value a || value x) = true
    rw [ha]
    rfl
  refine ⟨hw, ?_, ?_⟩
  · show (value Form.blank || value (fill h (Form.beside a x))) = true
    rw [hid, hw]
    rfl
  · rw [what_a_protocol_keeps]
    rfl

/-! ## Part 5. A protocol strikes once; marks one inside the next -/

/-- Once a place is marked, nothing a protocol draws there changes any side outside. So a protocol
strikes a side outside at most once: at its first drawing. -/
theorem once_a_place_is_marked_nothing_a_protocol_draws_there_changes_any_side_outside (h : Hole)
    (a x : Form) (hx : value x = true) :
    value (fill h (Form.beside a x)) = value (fill h x) := by
  apply APFMark.what_a_hole_makes_of_an_arrangement_goes_by_its_value
  show (value a || value x) = value x
  rw [hx]
  exact Bool.or_true _

/-- Through marks one inside the next, the sides alternate. -/
theorem through_marks_one_inside_the_next_the_sides_alternate (x : Form) (n : Nat) :
    value ((Form.cross^[n + 1]) x) = !(value ((Form.cross^[n]) x)) := by
  rw [Function.iterate_succ_apply']
  rfl

/-- The wave from one end is the wave from the other end turned over. -/
theorem the_wave_from_the_marked_end_is_the_wave_from_the_unmarked_end_turned_over (n : Nat) :
    oscillator true n = !(oscillator false n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (!(oscillator true n)) = !(!(oscillator false n))
    rw [ih]

/-- A drawing at the innermost place turns every side of the nest over: marks one inside the next read
the wave, and one drawing inside them all moves the whole wave one step. -/
theorem a_drawing_at_the_innermost_place_turns_every_side_of_the_nest_over (a x : Form)
    (ha : value a = true) (hx : value x = false) (n : Nat) :
    value ((Form.cross^[n]) (Form.beside a x)) = !(value ((Form.cross^[n]) x)) := by
  have hw : value (Form.beside a x) = true := by
    show (value a || value x) = true
    rw [ha]
    rfl
  rw [APFPaper5.K1.the_wave_is_read_going_out_through_marks_one_inside_the_next,
    APFPaper5.K1.the_wave_is_read_going_out_through_marks_one_inside_the_next, hw, hx]
  exact the_wave_from_the_marked_end_is_the_wave_from_the_unmarked_end_turned_over n

end APFMark.OnePlace

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_in_the_marks_half_a_place_whose_record_is_drawn_stays_drawn_through_its_re_entry_and_a_place_whose_record_is_not_drawn_re_enters_and_the_re_entry_keeps_that_record
title: E-S2, the two bridges set against the marks half of the world of record. At a place with a mark that has its one cell inside, under the feed-back as the mark's re-entry: where the place's record is drawn it stays drawn and the side stays (a kept record is a mark that stays drawn); where it is not drawn the side reads as a mark that re-enters (a held state is a mark that re-enters); so the ruling's typed form holds at every state that draws exactly its kept records and fails for a distinction whose record is kept; and in word form the re-entry itself keeps that place's record
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Amendment E, item E-S2 (taken by the author 2026-11-27 22:05 Pacific: "I take E"), and
 the author's "Proceed" of 2026-11-28 06:05. The two rulings: "a kept record is a mark that stays drawn" (yes,
 2026-11-25 19:44 Pacific, recorded in Def_APFMark_MarksDrawnAndArrangementsWithAHole) and "a held state is a mark
 that re-enters" (2026-11-26 20:39 Pacific, typed in Def_APFSib_AHeldStateIsAMarkThatReEnters and, way B, in
 Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords, both carried here byte for
 byte from this seat's tree). Def_APFSib_AKeptRecordOfAPlaceOfTheMarksHalfReadAsThePlacesOwnCellDrawn. The builder's files of 2026-11-26 on the feed-back (Part 3 of Thm_APFMark_the_feed_back_of_a_mark_into_the_cell_…)
 and on the world of marks in word form (what a wire keeps; the feed-back can change the side), used as they stand.
status: Theorems about the SUPPLIED marks half of the world of record (APFMark.Inside, whose states the word form
 APFMark.Words shares) and about the two places of its two modulators. The ruling of 2026-11-26 is used as a
 definition to test, not assumed. Reading a kept record of a place as the place's own cell drawn is the reading of the
 builder's feed-back file ("held by its record"), not ruled. Nothing is derived from the inputs.
statement: in words.
 1. The crossing read by the basement's value turns a value over; the wave is a mark that re-enters; a mark that
    re-enters changes at every step.
 2. Where a place's own cell is drawn, through any number of steps of the feed-back it stays drawn and the
    place's side stays marked.
 3. Where a place with a mark that has its one cell inside has its own cell not drawn, its side read along the
    feed-back is a mark that re-enters; where the own cell is drawn, it is not.
 4. With a kept record of a place read as its own cell drawn: every state that draws its kept records is held on
    them under the feed-back; at every state that draws exactly its kept records, the side of a place whose
    record is not kept is a mark that re-enters along the feed-back.
 5. The ruling's first typed form fails, in every context with such a place, for the distinction whose record is
    kept. Way B's form, held relative to the records with the place re-entering, holds at a state whose run stays
    allowed exactly when the place's own cell is not drawn.
 6. In word form the feed-back at such a place keeps that place's record.
 7. Both places of the world of record's two modulators are such places: the theorems hold at each.
 8. The law of calling, in place: a mark drawn twice beside a form simplifies to it drawn once, and reads the
    same; a record kept twice is one record.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Not claimed: that the inputs'
 own contexts have held states; that the step of re-entry is time.
-/
import Definitions.Def_APFSib_AHeldStateIsAMarkThatReEnters
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
import Definitions.Def_APFMark_TwoModulatorsInOneContext
import Definitions.Def_APFSib_AKeptRecordOfAPlaceOfTheMarksHalfReadAsThePlacesOwnCellDrawn
import Theorems.Thm_APFMark_the_feed_back_of_a_mark_into_the_cell_inside_it_is_the_wave_unheld_the_side_turns_over_at_every_step_and_held_by_its_record_the_side_stays_while_the_wave_runs_on_unseen
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side

set_option autoImplicit false

namespace APFSib.MarksHalf

open LawsOfForm APFMark.Inside APFSib.Basement

/-! 1. The wave and a mark that re-enters. -/

theorem the_crossing_turns_a_value_over (b : Bool) : value (Form.cross (normal b)) = !b := by
  cases b <;> rfl

theorem the_wave_is_a_mark_that_re_enters (b : Bool) : ReEnters (oscillator b) := by
  intro t
  rw [the_crossing_turns_a_value_over]
  rfl

theorem a_mark_that_re_enters_changes_at_every_step (f : ℕ → Bool) (h : ReEnters f) (t : ℕ) :
    f (t + 1) ≠ f t := by
  rw [h t, the_crossing_turns_a_value_over]
  cases f t <;> decide

/-! 2. A kept record is a mark that stays drawn. -/

theorem a_place_whose_record_is_drawn_stays_drawn_through_its_re_entry (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (z : St g) (h : value (z.1 i) = true) (n : ℕ) :
    value (((runWire g.dims (feedBack g i j))^[n] z).1 i) = true ∧
      sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) = true := by
  refine ⟨?_, held_by_its_record_the_side_stays_marked_through_the_feed_back g i j z h n⟩
  rw [any_number_of_steps_of_the_feed_back_leave_every_cell_of_a_place]
  exact h

/-! 3. A place whose record is not drawn re-enters. -/

theorem a_place_whose_record_is_not_drawn_reads_as_a_mark_that_re_enters (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (z : St g)
    (h : value (z.1 i) = false) :
    ReEnters (fun t => sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[t] z)) := by
  have e : (fun t => sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[t] z)) =
      oscillator (sideAt g.dims g.content i z) := by
    funext t
    exact unheld_the_side_goes_with_the_wave g i j hc z h t
  rw [e]
  exact the_wave_is_a_mark_that_re_enters _

theorem a_place_whose_record_is_drawn_does_not_re_enter (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (z : St g) (h : value (z.1 i) = true) :
    ¬ ReEnters (fun t => sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[t] z)) := by
  intro hr
  apply a_mark_that_re_enters_changes_at_every_step _ hr 0
  show sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[1] z) =
    sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[0] z)
  rw [held_by_its_record_the_side_stays_marked_through_the_feed_back g i j z h 1,
    held_by_its_record_the_side_stays_marked_through_the_feed_back g i j z h 0]

/-! 4. The ruling's typed form, with a kept record of a place read as its own cell drawn (`drawnAllows`). -/

theorem every_state_that_draws_its_kept_records_is_held_on_them (g : Ctx) (K : Finset (Fin (g.dims.1 + 1)))
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (x : St g) (hx : ∀ r ∈ K, value (x.1 r) = true) :
    HeldOn (drawnAllows g) K (runWire g.dims (feedBack g i j)) x := by
  intro t r hr
  show value (((runWire g.dims (feedBack g i j))^[t] x).1 r) = true
  rw [any_number_of_steps_of_the_feed_back_leave_every_cell_of_a_place]
  exact hx r hr

theorem at_a_state_that_draws_exactly_its_kept_records_an_unkept_place_re_enters (g : Ctx)
    (K : Finset (Fin (g.dims.1 + 1))) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (hi : i ∉ K) (x : St g)
    (hx : ∀ r, value (x.1 r) = true ↔ r ∈ K) :
    HeldOn (drawnAllows g) K (runWire g.dims (feedBack g i j)) x ∧
      ReEnters (fun t => sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[t] x)) := by
  refine ⟨every_state_that_draws_its_kept_records_is_held_on_them g K i j x (fun r hr => (hx r).mpr hr), ?_⟩
  have h : value (x.1 i) = false := by
    cases hv : value (x.1 i)
    · rfl
    · exact absurd ((hx i).mp hv) hi
  exact a_place_whose_record_is_not_drawn_reads_as_a_mark_that_re_enters g i j hc x h

/-! 5. The typed ruling fails for a distinction whose record is kept. -/

theorem the_typed_ruling_fails_for_a_distinction_whose_record_is_kept (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) :
    ¬ HeldIsAMarkThatReEnters (fun d z => sideAt g.dims g.content d z) (drawnAllows g) {i}
      (runWire g.dims (feedBack g i j)) i := by
  intro hr
  let z : St g := (fun _ => marked, fun _ => Form.blank)
  have hz : value (z.1 i) = true := rfl
  have hheld := every_state_that_draws_its_kept_records_is_held_on_them g {i} i j z
    (fun r hr' => by rw [Finset.mem_singleton.mp hr']; exact hz)
  exact a_place_whose_record_is_drawn_does_not_re_enter g i j z hz (hr z hheld)

/-- 5'. Way B (the wording proposed for the basement): a state is held on a place relative to the kept records
when its run of re-entry stays allowed and the place re-enters along it. In the marks half, a state whose run
stays allowed is held on the place exactly when the place's own cell is not drawn. -/
theorem held_on_a_place_relative_to_the_records_exactly_when_its_own_cell_is_not_drawn (g : Ctx)
    (K : Finset (Fin (g.dims.1 + 1))) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) (x : St g)
    (hx : HeldOn (drawnAllows g) K (runWire g.dims (feedBack g i j)) x) :
    HeldOnD (fun d z => sideAt g.dims g.content d z) (drawnAllows g) K (runWire g.dims (feedBack g i j)) i x ↔
      value (x.1 i) = false := by
  constructor
  · intro h
    cases hv : value (x.1 i)
    · rfl
    · exact absurd h.2 (a_place_whose_record_is_drawn_does_not_re_enter g i j x hv)
  · intro h
    exact ⟨hx, a_place_whose_record_is_not_drawn_reads_as_a_mark_that_re_enters g i j hc x h⟩

/-! 6. In word form the re-entry keeps the place's record. -/

theorem in_word_form_the_feed_back_keeps_the_record_of_the_place_it_re_enters (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) :
    i ∈ APFMark.Words.keptFrag g g g (APFMark.Words.Fr.wire g (feedBack g i j)) :=
  (APFMark.Words.what_a_wire_keeps g (feedBack g i j) i).mpr
    (the_feed_back_can_change_the_side_of_the_place g i j hc)

/-! 7. The two places of the world of record's two modulators. -/

theorem the_first_modulators_place_has_a_mark_with_its_cell_inside :
    twoModulators.content 0 =
      Expr.cross (Expr.var (twoModulators.dims.1 + 1 + (0 : Fin (twoModulators.dims.2 + 1)).val)) := rfl

theorem the_second_modulators_place_has_a_mark_with_its_cell_inside :
    twoModulators.content 1 =
      Expr.cross (Expr.var (twoModulators.dims.1 + 1 + (9 : Fin (twoModulators.dims.2 + 1)).val)) := rfl

/-- The six together, at any place with a mark that has its one cell inside. -/
theorem at_a_place_with_a_mark_round_its_own_cell (g : Ctx) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))
    (hc : g.content i = Expr.cross (Expr.var (g.dims.1 + 1 + j.val))) :
    (∀ z : St g, value (z.1 i) = true → ∀ n : ℕ,
      value (((runWire g.dims (feedBack g i j))^[n] z).1 i) = true ∧
        sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[n] z) = true) ∧
    (∀ z : St g, value (z.1 i) = false →
      ReEnters (fun t => sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[t] z))) ∧
    (∀ (K : Finset (Fin (g.dims.1 + 1))), i ∉ K → ∀ x : St g, (∀ r, value (x.1 r) = true ↔ r ∈ K) →
      HeldOn (drawnAllows g) K (runWire g.dims (feedBack g i j)) x ∧
        ReEnters (fun t => sideAt g.dims g.content i ((runWire g.dims (feedBack g i j))^[t] x))) ∧
    ¬ HeldIsAMarkThatReEnters (fun d z => sideAt g.dims g.content d z) (drawnAllows g) {i}
      (runWire g.dims (feedBack g i j)) i ∧
    (∀ (K : Finset (Fin (g.dims.1 + 1))) (x : St g), HeldOn (drawnAllows g) K (runWire g.dims (feedBack g i j)) x →
      (HeldOnD (fun d z => sideAt g.dims g.content d z) (drawnAllows g) K (runWire g.dims (feedBack g i j)) i x ↔
        value (x.1 i) = false)) ∧
    i ∈ APFMark.Words.keptFrag g g g (APFMark.Words.Fr.wire g (feedBack g i j)) :=
  ⟨fun z h n => a_place_whose_record_is_drawn_stays_drawn_through_its_re_entry g i j z h n,
    fun z h => a_place_whose_record_is_not_drawn_reads_as_a_mark_that_re_enters g i j hc z h,
    fun K hi x hx => at_a_state_that_draws_exactly_its_kept_records_an_unkept_place_re_enters g K i j hc hi x hx,
    the_typed_ruling_fails_for_a_distinction_whose_record_is_kept g i j,
    fun K x hx => held_on_a_place_relative_to_the_records_exactly_when_its_own_cell_is_not_drawn g K i j hc x hx,
    in_word_form_the_feed_back_keeps_the_record_of_the_place_it_re_enters g i j hc⟩

/-- The theorem of the file: at both places of the world of record's two modulators. -/
theorem at_the_two_modulators_a_drawn_record_stays_drawn_an_undrawn_place_re_enters_and_the_re_entry_keeps_its_record :
    let F := fun (i : Fin (twoModulators.dims.1 + 1)) (j : Fin (twoModulators.dims.2 + 1)) =>
      (∀ z : St twoModulators, value (z.1 i) = true → ∀ n : ℕ,
        value (((runWire twoModulators.dims (feedBack twoModulators i j))^[n] z).1 i) = true ∧
          sideAt twoModulators.dims twoModulators.content i
            ((runWire twoModulators.dims (feedBack twoModulators i j))^[n] z) = true) ∧
      (∀ z : St twoModulators, value (z.1 i) = false →
        ReEnters (fun t => sideAt twoModulators.dims twoModulators.content i
          ((runWire twoModulators.dims (feedBack twoModulators i j))^[t] z))) ∧
      (∀ (K : Finset (Fin (twoModulators.dims.1 + 1))), i ∉ K → ∀ x : St twoModulators,
        (∀ r, value (x.1 r) = true ↔ r ∈ K) →
          HeldOn (drawnAllows twoModulators) K (runWire twoModulators.dims (feedBack twoModulators i j)) x ∧
          ReEnters (fun t => sideAt twoModulators.dims twoModulators.content i
            ((runWire twoModulators.dims (feedBack twoModulators i j))^[t] x))) ∧
      ¬ HeldIsAMarkThatReEnters (fun d z => sideAt twoModulators.dims twoModulators.content d z)
        (drawnAllows twoModulators) {i} (runWire twoModulators.dims (feedBack twoModulators i j)) i ∧
      (∀ (K : Finset (Fin (twoModulators.dims.1 + 1))) (x : St twoModulators),
        HeldOn (drawnAllows twoModulators) K (runWire twoModulators.dims (feedBack twoModulators i j)) x →
        (HeldOnD (fun d z => sideAt twoModulators.dims twoModulators.content d z) (drawnAllows twoModulators) K
          (runWire twoModulators.dims (feedBack twoModulators i j)) i x ↔ value (x.1 i) = false)) ∧
      i ∈ APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators (feedBack twoModulators i j))
    F 0 0 ∧ F 1 9 := by
  intro F
  exact ⟨at_a_place_with_a_mark_round_its_own_cell twoModulators 0 0
      the_first_modulators_place_has_a_mark_with_its_cell_inside,
    at_a_place_with_a_mark_round_its_own_cell twoModulators 1 9
      the_second_modulators_place_has_a_mark_with_its_cell_inside⟩

/-! 8. The law of calling, for the lead asked at 06:09 on 2026-11-28: a mark drawn twice is the mark drawn once. -/

/-- In the basement's arithmetic, a mark drawn twice beside a form simplifies to the mark drawn once beside it:
the law of calling, in place. -/
theorem calling_a_mark_drawn_twice_beside_a_form_simplifies_to_it_drawn_once (x : Form) :
    Simplifies (Form.beside marked (Form.beside marked x)) (Form.beside marked x) :=
  Simplifies.trans (Simplifies.arrangement (ArrangementEq.symm (ArrangementEq.assoc marked marked x)))
    (Simplifies.left x Simplifies.number)

/-- And it reads the same. -/
theorem calling_a_mark_drawn_twice_beside_a_form_reads_as_it_drawn_once (x : Form) :
    value (Form.beside marked (Form.beside marked x)) = value (Form.beside marked x) := rfl

/-- A record kept twice is one record. -/
theorem a_record_kept_twice_is_one_record {Rec : Type*} [DecidableEq Rec] (K : Finset Rec) (r : Rec) :
    insert r (insert r K) = insert r K :=
  Finset.insert_eq_of_mem (Finset.mem_insert_self r K)

end APFSib.MarksHalf

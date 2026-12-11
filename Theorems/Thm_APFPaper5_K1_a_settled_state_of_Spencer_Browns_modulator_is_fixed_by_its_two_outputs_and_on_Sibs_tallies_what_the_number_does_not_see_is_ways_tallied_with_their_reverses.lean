/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses
title: A settled state of Spencer-Brown's modulator, and its input, are fixed by its two outputs; and on Sib's
 tallies of unit ways, what the number does not see is ways tallied with their reverses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 12:33 Pacific: "havent we started to derive ways
 from the raw marks superposition?"; and 12:36: "yes", to this seat's offer to type the corollary that each
 settled state of the eight-mark modulator is fixed by its two outputs, and to restate the gap as whether a
 making tells a way tallied with its reverse from nothing. Rulings named, not consumed: a held state is a
 mark that re-enters, with Chapter 11 in the basement (26 November, 20:39; Sib's chain version 2, row C12);
 a way once fully round counts as its reverse (19 November 05:17 HST; row C4). Used by the chain with no
 ruling: numbers add where ways meet and a way and its reverse cancel (row U2). Imported: this seat's
 modulator file of 2026-11-25 (settled_at_unmarked_input_is_one_of_two, settled_at_marked_input_is_one_of_two);
 Sib's tally definitions (APFSib.UnitWays) and her theorems of 2026-12-01 (APFSib.TallyThm: numT_r to numT_z,
 sum_uway, tallies_with_one_number_score_alike, a_way_tallied_with_its_opposite_has_number_nought,
 with_the_agreement_a_way_tallied_with_its_opposite_scores_four_with_itself), cited and not retyped.
 FOUNDATION_INPUTS is not consumed.
status: PROVED, of the archive's modulator and of Sib's SUPPLIED tallies. That a held state is this modulator,
 that a place holds a tally, and which table a making reads, are not derived.
statement: in words.
 1. (a_settled_state_is_one_of_four) A state of the eight-mark modulator that one more step leaves as it is
    is one of four: two at the unmarked input, two at the marked.
 2. (a_settled_state_and_its_input_are_fixed_by_its_two_outputs) Two settled states, at any inputs, whose
    two outputs (marks 3 and 7) read alike are the same state at the same input.
 3. (the_input_of_a_settled_state_is_whether_its_two_outputs_read_alike) The input is marked exactly when
    the two outputs read alike.
 4. (the_two_outputs_of_a_settled_state_fix_all_eight_of_its_marks) One map from two values to eight marks
    gives every settled state from its two outputs. So once it settles, the re-entering mark holds nothing
    beyond its two outputs.
 5. (each_pair_of_outputs_is_read_from_exactly_one_settled_state) Each of the four pairs of outputs is read
    from exactly one settled state with its input.
 6. (two_tallies_have_one_number_exactly_when_what_one_holds_more_it_holds_as_often_of_each_way_as_of_its_reverse)
    Two tallies of unit ways have one number exactly when, way by way, what one holds more than the other
    it holds as often of the way crossed on both outputs. So a tally's content beyond its number is ways
    tallied with their reverses, and nothing else.
 7. (a_way_tallied_with_its_reverse_is_not_the_empty_tally) It is not nothing.
 8. (no_reading_through_the_number_tells_a_way_tallied_with_its_reverse_from_the_empty_tally,
    no_score_tells_a_way_tallied_with_its_reverse_from_the_empty_tally) Yet any reading that goes through
    the number, the score among them, gives it what it gives the empty tally.
 9. (the_count_and_the_agreement_tell_a_way_tallied_with_its_reverse_from_the_empty_tally) The count of
    ways on its heading reads two against nought, and the agreement of it with itself reads four against
    nought.
note: What it shows. On the 26 November ruling, anything held is a mark that re-enters. For the one
 re-entering form typed here, the eight-mark modulator, a settled state carries nothing beyond its two
 outputs. On Sib's tallies, what lies beyond the number is exactly ways tallied with their reverses. The
 score does not see them; the count and the agreement do. So the gap, stated on tallies: does a making tell
 a way tallied with its reverse from nothing? Equivalently, does a making read a place's count of ways, or
 only its number? Sib's item 9 asks that crossing a way turns the table over; that condition picks the
 overlap over the agreement, and it is asked and not derived. What it does not show: that every held state
 is this modulator, that a place holds a tally, or which table a making reads. The restatement does not
 narrow the gap. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K1_Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn_his_crossing_fed_back_is_one_distinction_turned_over_and_his_memory_settles
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell

set_option autoImplicit false

open LawsOfForm APFPaper5.K1 APFPaper6.TurnRule3 APFSib.UnitWays APFSib.TallyThm

namespace APFPaper5.K1.SettledByTwoOutputs

/-- **1. A settled state is one of four.** -/
theorem a_settled_state_is_one_of_four (a : Bool) (s : Fin 8 → Bool) (hs : eightStep a s = s) :
    (a = false ∧ (s = ![false, false, true, false, true, false, false, true] ∨
        s = ![true, false, false, true, false, false, true, false])) ∨
      (a = true ∧ (s = ![false, false, true, false, false, true, true, false] ∨
        s = ![false, true, false, true, false, false, false, true])) := by
  cases a
  · exact Or.inl ⟨rfl, settled_at_unmarked_input_is_one_of_two s hs⟩
  · exact Or.inr ⟨rfl, settled_at_marked_input_is_one_of_two s hs⟩

/-- **2. A settled state and its input are fixed by its two outputs.** -/
theorem a_settled_state_and_its_input_are_fixed_by_its_two_outputs (a a' : Bool) (s s' : Fin 8 → Bool)
    (hs : eightStep a s = s) (hs' : eightStep a' s' = s') (h3 : s 3 = s' 3) (h7 : s 7 = s' 7) :
    a = a' ∧ s = s' := by
  rcases a_settled_state_is_one_of_four a s hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases a_settled_state_is_one_of_four a' s' hs' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    revert h3 h7 <;> decide

/-- **3. The input is marked exactly when the two outputs read alike.** -/
theorem the_input_of_a_settled_state_is_whether_its_two_outputs_read_alike (a : Bool) (s : Fin 8 → Bool)
    (hs : eightStep a s = s) : a = decide (s 3 = s 7) := by
  rcases a_settled_state_is_one_of_four a s hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

/-- **4. The two outputs fix all eight marks.** -/
theorem the_two_outputs_of_a_settled_state_fix_all_eight_of_its_marks :
    ∃ f : Bool → Bool → Fin 8 → Bool, ∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
      s = f (s 3) (s 7) := by
  refine ⟨fun x y => if x then (if y then ![false, true, false, true, false, false, false, true]
      else ![true, false, false, true, false, false, true, false])
    else (if y then ![false, false, true, false, true, false, false, true]
      else ![false, false, true, false, false, true, true, false]), ?_⟩
  intro a s hs
  rcases a_settled_state_is_one_of_four a s hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

/-- **5. Each pair of outputs is read from exactly one settled state.** -/
theorem each_pair_of_outputs_is_read_from_exactly_one_settled_state (x y : Bool) :
    ∃! p : Bool × (Fin 8 → Bool), eightStep p.1 p.2 = p.2 ∧ p.2 3 = x ∧ p.2 7 = y := by
  have uniq : ∀ (q : Bool × (Fin 8 → Bool)) (b : Bool) (t : Fin 8 → Bool),
      eightStep q.1 q.2 = q.2 → eightStep b t = t → t 3 = q.2 3 → t 7 = q.2 7 → (b, t) = q := by
    intro q b t hq ht h3 h7
    obtain ⟨e1, e2⟩ := a_settled_state_and_its_input_are_fixed_by_its_two_outputs b q.1 t q.2 ht hq h3 h7
    rw [e1, e2]
  cases x <;> cases y
  · refine ⟨(true, ![false, false, true, false, false, true, true, false]), ⟨by decide, rfl, rfl⟩, ?_⟩
    rintro ⟨b, t⟩ ⟨ht, h3, h7⟩
    exact uniq _ b t (by decide) ht h3 h7
  · refine ⟨(false, ![false, false, true, false, true, false, false, true]), ⟨by decide, rfl, rfl⟩, ?_⟩
    rintro ⟨b, t⟩ ⟨ht, h3, h7⟩
    exact uniq _ b t (by decide) ht h3 h7
  · refine ⟨(false, ![true, false, false, true, false, false, true, false]), ⟨by decide, rfl, rfl⟩, ?_⟩
    rintro ⟨b, t⟩ ⟨ht, h3, h7⟩
    exact uniq _ b t (by decide) ht h3 h7
  · refine ⟨(true, ![false, true, false, true, false, false, false, true]), ⟨by decide, rfl, rfl⟩, ?_⟩
    rintro ⟨b, t⟩ ⟨ht, h3, h7⟩
    exact uniq _ b t (by decide) ht h3 h7

/-- **6. One number exactly when the difference is ways tallied with their reverses.** -/
theorem two_tallies_have_one_number_exactly_when_what_one_holds_more_it_holds_as_often_of_each_way_as_of_its_reverse
    (n n' : Tally) :
    numT n = numT n' ↔ ∀ v : UWay, n (oppU v) - n' (oppU v) = n v - n' v := by
  constructor
  · intro h
    have hr := congrArg Num4.r h
    have hx := congrArg Num4.x h
    have hy := congrArg Num4.y h
    have hz := congrArg Num4.z h
    rw [numT_r, numT_r] at hr
    rw [numT_x, numT_x] at hx
    rw [numT_y, numT_y] at hy
    rw [numT_z, numT_z] at hz
    rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> simp only [oppU, Bool.not_true, Bool.not_false] <;> omega
  · intro h
    have h1 := h (true, false, false)
    have h2 := h (true, false, true)
    have h3 := h (false, false, false)
    have h4 := h (false, false, true)
    simp only [oppU, Bool.not_false, Bool.not_true] at h1 h2 h3 h4
    ext
    · rw [numT_r, numT_r]; omega
    · rw [numT_x, numT_x]; omega
    · rw [numT_y, numT_y]; omega
    · rw [numT_z, numT_z]; omega

/-- **7. A way tallied with its reverse is not nothing.** -/
theorem a_way_tallied_with_its_reverse_is_not_the_empty_tally (w : UWay) :
    (fun v => single w v + single (oppU w) v) ≠ fun _ => (0 : ℤ) := by
  intro h
  have e := congrFun h w
  obtain ⟨a, b, c⟩ := w
  cases a <;> cases b <;> cases c <;> simp [single, oppU] at e

theorem the_number_of_the_empty_tally_is_nought : numT (fun _ => 0) = ⟨0, 0, 0, 0⟩ := by
  ext <;> simp [numT]

/-- **8. No reading through the number tells it from nothing.** -/
theorem no_reading_through_the_number_tells_a_way_tallied_with_its_reverse_from_the_empty_tally
    {α : Type} (F : Num4 → α) (w : UWay) :
    F (numT (fun v => single w v + single (oppU w) v)) = F (numT (fun _ => 0)) := by
  rw [a_way_tallied_with_its_opposite_has_number_nought, the_number_of_the_empty_tally_is_nought]

/-- **8. So no score does.** -/
theorem no_score_tells_a_way_tallied_with_its_reverse_from_the_empty_tally (w : UWay) (m : Tally) :
    scoreT (fun v => single w v + single (oppU w) v) m = scoreT (fun _ => 0) m :=
  tallies_with_one_number_score_alike _ _
    (no_reading_through_the_number_tells_a_way_tallied_with_its_reverse_from_the_empty_tally id w) m

/-- **9. The count and the agreement tell it from nothing.** -/
theorem the_count_and_the_agreement_tell_a_way_tallied_with_its_reverse_from_the_empty_tally (w : UWay) :
    countOn w.1 (fun v => single w v + single (oppU w) v) = 2 ∧ countOn w.1 (fun _ => 0) = 0 ∧
      agreeT (fun v => single w v + single (oppU w) v) (fun v => single w v + single (oppU w) v) = 4 ∧
      agreeT (fun _ => 0) (fun _ => 0) = 0 := by
  refine ⟨?_, by simp [countOn], with_the_agreement_a_way_tallied_with_its_opposite_scores_four_with_itself w,
    by simp [agreeT]⟩
  obtain ⟨a, b, c⟩ := w
  cases a <;> cases b <;> cases c <;> simp [countOn, sum_uway, single, oppU]

end APFPaper5.K1.SettledByTwoOutputs

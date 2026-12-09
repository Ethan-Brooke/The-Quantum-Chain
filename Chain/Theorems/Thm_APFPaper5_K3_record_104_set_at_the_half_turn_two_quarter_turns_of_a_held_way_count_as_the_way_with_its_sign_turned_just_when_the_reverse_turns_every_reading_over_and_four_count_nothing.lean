/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K3_record_104_set_at_the_half_turn_two_quarter_turns_of_a_held_way_count_as_the_way_with_its_sign_turned_just_when_the_reverse_turns_every_reading_over_and_four_count_nothing
title: Record 104 set at the half turn: two quarter turns of a held way count as the way with its sign turned
 exactly when the reverse turns every reading over; and four would count nothing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 16:16 Pacific: "yes, lets get this all corrected
 and in the tree in lean", to this seat's finding of 16:15 that pass 369 set record 104 at four quarter turns
 where its own picture brings the side back at two. A direction; not a ruling. Rulings used, by the records on
 file: record 104, 3 December 18:14 Pacific, a held side turned over and brought back by carrying on the same
 turn is the same with a sign turned, with the picture he was shown at 18:11 (the held thing an arrow on a
 line turning a quarter turn at a time; the side reads the line and not the arrowhead); 20 November 13:10
 HST, numbers multiply along a way and add where ways meet. Agreeing with them: 19 November 05:17 HST,
 recorded by the pull-back seat, a way once fully round counts as its reverse where two ways meet, a way's
 number turning at half the rate of its heading (record 104's own note). Pass 350 (row 328): a turn that takes
 the held line to the line square to it, done twice, is the reverse. Sib, MSG 104 of 16:08: once fully round
 read as the knock done twice. Imported: row 368 (pass 369), whose setting this file corrects.
status: PROVED, of Sib's SUPPLIED tallies. Record 104 enters as a hypothesis (h104). Readings of this seat:
 that record 104's side is a unit way's line (its heading, and whether its two outputs read alike, written out in
 each statement) and its arrow is the way;
 that its quarter turn is the knock; and that a held way with its sign turned is tallied as minus its tally
 (13:10). Row 368's setting, record 104 at four quarter turns, is withdrawn; its theorems stay true as stated.
statement: in words.
 1. (a_quarter_turn_takes_a_ways_line_to_the_line_square_to_it_and_a_second_brings_the_line_back_with_the_arrow_reversed)
    Record 104's picture on unit ways. A knocked way meets the way as nought and its line is the other line.
    Knocked twice, the line is back and the way is its reverse, not itself.
 2. (two_unit_ways_on_one_line_are_a_way_and_its_reverse) Two ways on one heading share a line exactly when
    they are one way or a way and its reverse: the line does not read the arrow.
 3. (record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over) Two quarter turns
    of a held way count as the way with its sign turned, against every tally, exactly when the reverse turns
    every reading over.
 4. (so_a_way_held_with_its_reverse_is_unseen_by_every_count) So a way held with its reverse scores nothing
    against any tally.
 5. (so_with_the_common_knock_keeping_the_score_a_realized_tally_is_its_number) With row 367's first
    condition, two tallies A2 realizes for that score with one number are one.
 6. (the_oriented_count_meets_record_104_at_the_half_turn_and_is_not_nought) The overlap meets it, and is
    not nought.
 7. (control_the_agreement_count_does_not_meet_it) Control: the agreement count does not.
 8. (a_count_that_reads_ways_only_by_their_lines_meets_it_only_as_nought) A count that reads each way only
    by its line meets record 104 only as nought: what record 104 lets a count see is the sign.
 9. (set_at_four_quarter_turns_with_the_knock_as_the_turn_record_104_would_leave_every_count_nought) Set at
    four quarter turns, with the turn the knock, record 104 would make every count nought. That was row 368's
    setting.
note: What it corrects. Pass 369 set "turned over and brought back by carrying on" at four quarter turns and
 kept the sign apart from the knock. Record 104's picture brings the side back at two: one quarter turn takes
 the line to the line square to it, the second brings it back with the arrow reversed (statement 1, as pass 350
 typed). Set there, record 104 with 13:10 is the condition itself (statement 3), and 19 November 05:17 says the
 same of ways, a way's number turning half as fast as its heading. The law of crossing holds for what the side
 reads: two quarter turns bring the line back (statement 1). The sign is held and not recorded (19 November
 22:39 HST). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K3_by_the_rulings_on_a_way_once_fully_round_where_two_ways_meet_the_reverse_counts_as_the_way_with_its_sign_turned_so_a_way_held_with_its_reverse_is_unseen_by_every_count

set_option autoImplicit false

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFPaper5.K3.TheThreeReadings
  APFPaper5.K3.ReverseIsSignTurned

namespace APFPaper5.K3.HalfTurnIsSignTurned

/-- **1. A quarter turn takes a way's line to the line square to it; a second brings the line back with the
arrow reversed.** -/
theorem a_quarter_turn_takes_a_ways_line_to_the_line_square_to_it_and_a_second_brings_the_line_back_with_the_arrow_reversed :
    ∀ w : UWay, overlapU w (knockU w) = 0 ∧ ((knockU w).1, decide ((knockU w).2.1 = (knockU w).2.2)) ≠ (w.1, decide (w.2.1 = w.2.2)) ∧
      ((knockU (knockU w)).1, decide ((knockU (knockU w)).2.1 = (knockU (knockU w)).2.2)) = (w.1, decide (w.2.1 = w.2.2)) ∧ knockU (knockU w) = oppU w ∧ knockU (knockU w) ≠ w := by
  decide

/-- **2. Two ways on one heading share a line exactly when they are one way or a way and its reverse.** -/
theorem two_unit_ways_on_one_line_are_a_way_and_its_reverse :
    ∀ v w : UWay, (v.1, decide (v.2.1 = v.2.2)) = (w.1, decide (w.2.1 = w.2.2)) ↔ (v = w ∨ v = oppU w) := by
  decide

private theorem score_of_one_way (P : UWay → UWay → ℤ) (a : UWay) (m : Tally) :
    ∑ v, ∑ v', single a v * P v v' * m v' = ∑ v', P a v' * m v' := by
  simp [single]

private theorem score_of_minus_one_way (P : UWay → UWay → ℤ) (a : UWay) (m : Tally) :
    ∑ v, ∑ v', (fun u => -single a u) v * P v v' * m v' = -∑ v', P a v' * m v' := by
  simp [single, Finset.sum_neg_distrib]

/-- **3. Record 104 at the half turn holds exactly when the reverse turns every reading over.** -/
theorem record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over
    (P : UWay → UWay → ℤ) :
    (∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v * P v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * P v v' * m v') ↔
    (∀ w v, P (oppU w) v = -P w v) := by
  constructor
  · intro h104 w v
    have e := h104 w (single v)
    rw [((a_quarter_turn_takes_a_ways_line_to_the_line_square_to_it_and_a_second_brings_the_line_back_with_the_arrow_reversed w).2.2.2.1),
      score_of_one_way, score_of_minus_one_way] at e
    simpa [single] using e
  · intro hr w m
    rw [((a_quarter_turn_takes_a_ways_line_to_the_line_square_to_it_and_a_second_brings_the_line_back_with_the_arrow_reversed w).2.2.2.1),
      score_of_one_way, score_of_minus_one_way, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun v' _ => ?_)
    rw [hr, neg_mul]

/-- **4. So a way held with its reverse scores nothing against any tally.** -/
theorem so_a_way_held_with_its_reverse_is_unseen_by_every_count (P : UWay → UWay → ℤ)
    (h104 : ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v * P v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * P v v' * m v')
    (w : UWay) (m : Tally) :
    ∑ v, ∑ v', (single w v + single (oppU w) v) * P v v' * m v' = 0 := by
  have hr := (record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over P).1 h104 w
  simp only [add_mul, Finset.sum_add_distrib, score_of_one_way, hr, neg_mul, Finset.sum_neg_distrib,
    add_neg_cancel]

/-- **5. With the common knock keeping the score, a realized tally is its number.** -/
theorem so_with_the_common_knock_keeping_the_score_a_realized_tally_is_its_number
    (P : UWay → UWay → ℤ)
    (hS : ∀ n m : Tally,
      ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v')
    (h104 : ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v * P v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * P v v' * m v')
    (n n' : Tally) (hn : ∀ w, 0 ≤ n w) (hn' : ∀ w, 0 ≤ n' w)
    (hA2 : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') = (fun m : Tally => ∑ w, ∑ w', n w * P w w' * m w') →
      ∑ w, n w ≤ ∑ w, k w)
    (hA2' : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') = (fun m : Tally => ∑ w, ∑ w', n' w * P w w' * m w') →
      ∑ w, n' w ≤ ∑ w, k w)
    (h : numT n = numT n') : n = n' :=
  so_where_the_common_knock_keeps_the_score_and_the_reverse_carries_minus_the_number_a_realized_tally_is_its_number
    P hS
    (fun w hd => (record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over P).1 h104
      w (hd, false, false))
    n n' hn hn' hA2 hA2' h

/-- **6. The overlap meets record 104 at the half turn, and is not nought.** -/
theorem the_oriented_count_meets_record_104_at_the_half_turn_and_is_not_nought :
    (∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v * overlapU v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * overlapU v v' * m v') ∧
    overlapU (true, false, false) (true, false, false) ≠ 0 := by
  refine ⟨(record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over overlapU).2 ?_,
    by decide⟩
  decide

/-- **7. Control: the agreement count does not meet it.** -/
theorem control_the_agreement_count_does_not_meet_it :
    ¬ ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v * agreeU v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * agreeU v v' * m v' := by
  intro h104
  have e := (record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over agreeU).1 h104
    (true, false, false) (true, false, false)
  revert e
  decide

/-- **8. A count that reads each way only by its line meets record 104 only as nought.** -/
theorem a_count_that_reads_ways_only_by_their_lines_meets_it_only_as_nought (P : UWay → UWay → ℤ)
    (hline : ∀ w w' v, (w.1, decide (w.2.1 = w.2.2)) = (w'.1, decide (w'.2.1 = w'.2.2)) → P w v = P w' v)
    (h104 : ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v * P v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * P v v' * m v') :
    ∀ w v, P w v = 0 := by
  intro w v
  have hr := (record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over P).1 h104 w v
  have hl : P (oppU w) v = P w v :=
    hline (oppU w) w v ((two_unit_ways_on_one_line_are_a_way_and_its_reverse (oppU w) w).2 (Or.inr rfl))
  omega

/-- **9. Set at four quarter turns, with the turn the knock, record 104 would leave every count nought.** -/
theorem set_at_four_quarter_turns_with_the_knock_as_the_turn_record_104_would_leave_every_count_nought
    (P : UWay → UWay → ℤ)
    (h4 : ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', knockT (knockT (knockT (knockT (single w)))) v * P v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * P v v' * m v') :
    ∀ w v, P w v = 0 := by
  intro w v
  have e := h4 w (single v)
  simp only [knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way,
    (two_quarter_turns_turn_a_way_over_to_its_reverse_and_four_bring_it_back w).2] at e
  rw [score_of_one_way, score_of_minus_one_way] at e
  simp [single] at e
  omega

end APFPaper5.K3.HalfTurnIsSignTurned

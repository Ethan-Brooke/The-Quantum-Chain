/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K3_a_count_on_pairs_of_ways_that_the_common_knock_keeps_and_where_the_reverse_carries_minus_the_number_reads_a_tally_only_through_its_number_so_A2_realizes_it_by_its_number
title: A count on pairs of ways that the common knock keeps, and in which the reverse of a way carries minus its
 number, reads a tally only through its number; so under record 106 A2 realizes a tally by its number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04, by voice and then 15:33 Pacific: "Try it.", to this
 seat's route of 15:2x: that the job A2 compares by is the family of records an interface must draw, that a count
 reads exactly a way's number, and that "nothing more" said of collections of ways is the one step left. A
 direction; not a ruling. Rulings named, by the records on file: 19 November 09:43 HST, where ways that keep no
 record meet, what is counted is the ways one at a time and two at a time; 19 November 05:56 HST, u and -u are a
 mark's two own places; 20 November 13:52 and 14:04 HST, a way's number is exactly what a count can read of it,
 now or later, and nothing more; 16 November, carrying is held, not booked, and a common turn is unseen (his
 picture, confirmed); 21 November, what is recorded is the way round of one hold against another; record 106.
 Imported: row 354 (APFPaper5.K1.LeastCountTally), and through it row 353 and Sib's tally definitions and theorems.
 Sib's condition of 1 December (her row 270, item 9), that crossing a way turns the table over, is what statement
 2 derives here from two weaker conditions.
status: PROVED, of Sib's SUPPLIED tallies, on named hypotheses. (hk) the common knock keeps the count: a reading
 of the 16 and 21 November rulings that a common turn is unseen and that what is recorded is one hold against
 another, with a count at a making taken as a record. (hr) the reverse of a way carries minus its number as a
 count reads it against the way (h, F, F) of each heading: a reading of 05:56 HST with 13:52 HST, the reverse
 being the way with both outputs crossed. That a count is a table on pairs of unit ways summed over two tallies
 is the pairs-only ruling read on tallies (piece 1a, not there). That A2's job is what such counts read is a
 reading of record 106 and A2's binding. None is derived from the six inputs.
statement: in words. P is any table on pairs of unit ways.
 1. (the_knock_done_twice_is_the_reverse, the_knock_done_four_times_is_doing_nothing) Facts on unit ways.
 2. (where_the_common_knock_keeps_the_table_and_the_reverse_turns_its_reading_against_one_way_of_each_heading_over_the_reverse_turns_every_reading_over)
    If the common knock keeps P, and P read against the way (h, F, F) of each heading is turned over by
    reversing the first way, then reversing either way turns every reading of P over.
 3. (a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number) Then, summed over two tallies, P
    gives the same for any two tallies of one number, against every tally.
 4. (so_two_tallies_A2_realizes_for_such_a_count_with_one_number_are_one) So where A2's job is what P reads
    against every tally, two tallies of ways that A2 realizes with one number are one.
 5. (the_overlap_meets_both_conditions, control_the_agreement_is_kept_by_the_common_knock_and_the_reverse_does_not_turn_it_over)
    The overlap meets both conditions. Control: the agreement is kept by the common knock, the reverse does not
    turn it over, and it tells a way tallied with its reverse from the empty tally.
note: What it shows. Pairs only makes a count a table on pairs of ways. Two conditions on single ways (the
 common knock unseen, and the reverse carrying minus the number as read against one way of each heading) give
 that a way and its reverse cancel in every reading. That gives "nothing more" said of tallies: a count reads a
 tally only through its number. With record 106, A2 then strips every way held with its reverse, and a
 realized tally is its number. So the transfer holds for such counts: what is held scores by its number alone.
 What it does not show: that the two conditions are the rulings' content (they are readings, named above);
 that a place holds a tally (piece 1a); that A2's job is what such counts read and not the room (Sib's 14:35
 result says the room reads the count of ways); and anything about chances. The control shows that the second
 condition is load-bearing. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K1_on_Sibs_tallies_one_tally_of_each_number_holds_no_way_with_its_reverse_and_where_A2_realizes_the_cheapest_tally_that_does_a_job_it_holds_none_the_job_does_not_read

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.UnitWays APFSib.TallyThm APFPaper5.K1.SettledByTwoOutputs APFPaper5.K1.LeastCountTally

namespace APFPaper5.K3.CountsReadOnlyTheNumber

/-- **1. The knock done twice is the reverse.** -/
theorem the_knock_done_twice_is_the_reverse (w : UWay) : knockU (knockU w) = oppU w := by
  obtain ⟨a, b, c⟩ := w
  cases a <;> cases b <;> cases c <;> rfl

/-- **1. The knock done four times is doing nothing.** -/
theorem the_knock_done_four_times_is_doing_nothing (w : UWay) : knockU (knockU (knockU (knockU w))) = w := by
  obtain ⟨a, b, c⟩ := w
  cases a <;> cases b <;> cases c <;> rfl

/-- **2. Where the common knock keeps the table, and the reverse turns its reading against one way of each heading
over, the reverse turns every reading over.** -/
theorem where_the_common_knock_keeps_the_table_and_the_reverse_turns_its_reading_against_one_way_of_each_heading_over_the_reverse_turns_every_reading_over
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w')
    (hr : ∀ (w : UWay) (h : Bool), P (oppU w) (h, false, false) = -P w (h, false, false)) (w w' : UWay) :
    P (oppU w) w' = -P w w' := by
  have hk3 : ∀ x y, P x (knockU y) = P (knockU (knockU (knockU x))) y := by
    intro x y
    have e := hk (knockU (knockU (knockU x))) y
    rw [the_knock_done_four_times_is_doing_nothing] at e
    exact e
  have hcomm : ∀ x, knockU (knockU (knockU (oppU x))) = oppU (knockU (knockU (knockU x))) := by
    intro x
    obtain ⟨a, b, c⟩ := x
    cases a <;> cases b <;> cases c <;> rfl
  have step : ∀ y, (∀ x, P (oppU x) y + P x y = 0) → ∀ x, P (oppU x) (knockU y) + P x (knockU y) = 0 := by
    intro y hy x
    rw [hk3, hk3, hcomm]
    exact hy _
  have q0 : ∀ (h : Bool) (x : UWay), P (oppU x) (h, false, false) + P x (h, false, false) = 0 := by
    intro h x
    rw [hr]
    ring
  have q1 : ∀ (h : Bool) (x : UWay), P (oppU x) (h, true, false) + P x (h, true, false) = 0 := fun h =>
    step (h, false, false) (q0 h)
  have q2 : ∀ (h : Bool) (x : UWay), P (oppU x) (h, true, true) + P x (h, true, true) = 0 := fun h =>
    step (h, true, false) (q1 h)
  have q3 : ∀ (h : Bool) (x : UWay), P (oppU x) (h, false, true) + P x (h, false, true) = 0 := fun h =>
    step (h, true, true) (q2 h)
  obtain ⟨h, b, c⟩ := w'
  have e : P (oppU w) (h, b, c) + P w (h, b, c) = 0 := by
    cases b <;> cases c
    · exact q0 h w
    · exact q3 h w
    · exact q1 h w
    · exact q2 h w
  linarith

/-- **3. A table the reverse turns over reads a tally only through its number.** -/
theorem a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number
    (P : UWay → UWay → ℤ) (hcancel : ∀ w w', P (oppU w) w' = -P w w') (n n' m : Tally)
    (h : numT n = numT n') :
    ∑ w, ∑ w', n w * P w w' * m w' = ∑ w, ∑ w', n' w * P w w' * m w' := by
  have hd := (two_tallies_have_one_number_exactly_when_what_one_holds_more_it_holds_as_often_of_each_way_as_of_its_reverse
    n n').1 h
  have hR : ∀ w, ∑ w', P (oppU w) w' * m w' = -∑ w', P w w' * m w' := by
    intro w
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [hcancel]
    ring
  have hinv : Function.Involutive oppU := crossing_both_outputs_twice_gives_the_way_back
  have key : ∑ w, (n w - n' w) * ∑ w', P w w' * m w' = 0 := by
    have e := Equiv.sum_comp (Function.Involutive.toPerm oppU hinv)
      (fun w => (n w - n' w) * ∑ w', P w w' * m w')
    simp only [Function.Involutive.coe_toPerm] at e
    have e2 : ∑ w, (n (oppU w) - n' (oppU w)) * ∑ w', P (oppU w) w' * m w' =
        -∑ w, (n w - n' w) * ∑ w', P w w' * m w' := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hd w, hR w]
      ring
    linarith
  have split : ∀ k : Tally, ∑ w, ∑ w', k w * P w w' * m w' = ∑ w, k w * ∑ w', P w w' * m w' := by
    intro k
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    ring
  have diff : ∑ w, n w * ∑ w', P w w' * m w' - ∑ w, n' w * ∑ w', P w w' * m w' =
      ∑ w, (n w - n' w) * ∑ w', P w w' * m w' := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [split n, split n']
  linarith

/-- **4. So two tallies A2 realizes for such a count with one number are one.** -/
theorem so_two_tallies_A2_realizes_for_such_a_count_with_one_number_are_one
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w')
    (hr : ∀ (w : UWay) (h : Bool), P (oppU w) (h, false, false) = -P w (h, false, false))
    (n n' : Tally) (hn : ∀ w, 0 ≤ n w) (hn' : ∀ w, 0 ≤ n' w)
    (hA2 : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') = (fun m : Tally => ∑ w, ∑ w', n w * P w w' * m w') →
      ∑ w, n w ≤ ∑ w, k w)
    (hA2' : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') = (fun m : Tally => ∑ w, ∑ w', n' w * P w w' * m w') →
      ∑ w, n' w ≤ ∑ w, k w)
    (h : numT n = numT n') : n = n' := by
  have hcancel := where_the_common_knock_keeps_the_table_and_the_reverse_turns_its_reading_against_one_way_of_each_heading_over_the_reverse_turns_every_reading_over
    P hk hr
  exact where_the_job_goes_through_the_number_two_realized_tallies_of_one_number_are_one
    (fun k : Tally => fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w')
    (fun k k' hkk => funext fun m => a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number
      P hcancel k k' m hkk)
    n n' hn hn' hA2 hA2' h

/-- **5. The overlap meets both conditions.** -/
theorem the_overlap_meets_both_conditions :
    (∀ w w', overlapU (knockU w) (knockU w') = overlapU w w') ∧
      (∀ (w : UWay) (h : Bool), overlapU (oppU w) (h, false, false) = -overlapU w (h, false, false)) := by
  constructor
  · intro w w'
    obtain ⟨a, b, c⟩ := w
    obtain ⟨a', b', c'⟩ := w'
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide
  · intro w h
    obtain ⟨a, b, c⟩ := w
    cases a <;> cases b <;> cases c <;> cases h <;> decide

/-- **5. Control: the agreement is kept by the common knock, the reverse does not turn it over, and it tells a way
tallied with its reverse from the empty tally.** -/
theorem control_the_agreement_is_kept_by_the_common_knock_and_the_reverse_does_not_turn_it_over :
    (∀ w w', agreeU (knockU w) (knockU w') = agreeU w w') ∧
      agreeU (oppU (true, false, false)) (true, false, false) ≠ -agreeU (true, false, false) (true, false, false) ∧
      agreeT (fun v => single (true, false, false) v + single (oppU (true, false, false)) v)
        (fun v => single (true, false, false) v + single (oppU (true, false, false)) v) ≠
        agreeT (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, by decide, ?_⟩
  · intro w w'
    obtain ⟨a, b, c⟩ := w
    obtain ⟨a', b', c'⟩ := w'
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide
  · rw [with_the_agreement_a_way_tallied_with_its_opposite_scores_four_with_itself]
    simp [agreeT]

end APFPaper5.K3.CountsReadOnlyTheNumber

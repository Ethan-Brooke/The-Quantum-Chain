/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K3_where_every_hold_keeps_the_score_the_common_knock_keeps_the_table_and_a_way_meeting_its_reverse_alone_does_not_give_that_the_reverse_turns_every_reading_over
title: Where every hold keeps the score, the common knock keeps the table; and a way meeting its reverse alone
 does not give that the reverse turns every reading over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 15:51 Pacific: "we can derive some of those", of
 the three readings left by pass 367. A direction; not a ruling. Rulings and inputs used, by the records on
 file: 16 November 16:41 HST, a hold rearranges the listed distinctions by a permutation and K1's table is
 kept; 16 November 19:24 HST, a hold in the K layer keeps no record and has an admitted reverse; B06 at
 revision 2026-11-28.1, "A process that keeps no record changes nothing that is recorded" (installed
 2026-11-17.4); 20 November 17:50 HST, a turn in place is a hold (read of one context); this seat's theorems
 of 25 November that Spencer-Brown's modulator steps its two outputs by the quarter turn. Imported: row 366
 (pass 367).
status: PROVED, of Sib's SUPPLIED tallies. (hS) the score summed over two tallies is kept when every way of
 both is knocked. On file this is what a hold does to K1's table, and the common knock of every way at a
 place is a turn in place: that identification is this seat's reading.
statement: in words.
 1. (knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way) The tally of one way, knocked, is the
    tally of the knocked way.
 2. (a_score_summed_over_two_tallies_of_one_way_each_is_the_table) The score of two one-way tallies is the
    table's entry.
 3. (where_the_common_knock_keeps_the_score_it_keeps_the_table) If the common knock keeps the score summed
    over every two tallies, it keeps the table: the first condition of row 366.
 4. (so_where_the_common_knock_keeps_the_score_and_the_reverse_carries_minus_the_number_a_realized_tally_is_its_number)
    So with the second condition of row 366 alone left, two tallies A2 realizes for that score with one number
    are one.
 5. (control_a_table_the_common_knock_keeps_in_which_each_way_meets_its_reverse_as_minus_itself_and_the_reverse_still_does_not_turn_every_reading_over)
    Control: a table the common knock keeps, symmetric, in which each way meets its reverse as minus what it
    meets itself, and in which the reverse still does not turn every reading over: a way tallied with its
    reverse is seen by the way a quarter turn off.
note: What it shows. The first reading of pass 367 is no longer a reading of its own: it is what a hold does
 to K1's table, with the common knock taken as a turn in place. The second reading is shown not to come from a
 way meeting its reverse alone: it needs the reverse to carry minus the whole two-part number, as read against
 two ways a quarter turn apart. That is the ruling of 19 November 05:56 HST (u and -u) read with 20 November
 13:52 HST (a way's number is exactly what a count reads), and it stays a reading. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K3_a_count_on_pairs_of_ways_that_the_common_knock_keeps_and_where_the_reverse_carries_minus_the_number_reads_a_tally_only_through_its_number_so_A2_realizes_it_by_its_number

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.UnitWays APFSib.TallyThm APFPaper5.K3.CountsReadOnlyTheNumber

namespace APFPaper5.K3.TheThreeReadings

/-- **1. The tally of one way, knocked, is the tally of the knocked way.** -/
theorem knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way (w : UWay) :
    knockT (single w) = single (knockU w) := by
  funext v
  obtain ⟨a, b, c⟩ := w
  obtain ⟨a', b', c'⟩ := v
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-- **2. The score of two one-way tallies is the table's entry.** -/
theorem a_score_summed_over_two_tallies_of_one_way_each_is_the_table (P : UWay → UWay → ℤ) (a b : UWay) :
    ∑ v, ∑ v', single a v * P v v' * single b v' = P a b := by
  simp [single]

/-- **3. Where the common knock keeps the score, it keeps the table.** -/
theorem where_the_common_knock_keeps_the_score_it_keeps_the_table (P : UWay → UWay → ℤ)
    (hS : ∀ n m : Tally,
      ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v')
    (w w' : UWay) : P (knockU w) (knockU w') = P w w' := by
  have e := hS (single w) (single w')
  rw [knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way,
    knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way,
    a_score_summed_over_two_tallies_of_one_way_each_is_the_table,
    a_score_summed_over_two_tallies_of_one_way_each_is_the_table] at e
  exact e

/-- **4. So with the second condition alone left, a realized tally is its number.** -/
theorem so_where_the_common_knock_keeps_the_score_and_the_reverse_carries_minus_the_number_a_realized_tally_is_its_number
    (P : UWay → UWay → ℤ)
    (hS : ∀ n m : Tally,
      ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v')
    (hr : ∀ (w : UWay) (h : Bool), P (oppU w) (h, false, false) = -P w (h, false, false))
    (n n' : Tally) (hn : ∀ w, 0 ≤ n w) (hn' : ∀ w, 0 ≤ n' w)
    (hA2 : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') = (fun m : Tally => ∑ w, ∑ w', n w * P w w' * m w') →
      ∑ w, n w ≤ ∑ w, k w)
    (hA2' : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') = (fun m : Tally => ∑ w, ∑ w', n' w * P w w' * m w') →
      ∑ w, n' w ≤ ∑ w, k w)
    (h : numT n = numT n') : n = n' :=
  so_two_tallies_A2_realizes_for_such_a_count_with_one_number_are_one P
    (where_the_common_knock_keeps_the_score_it_keeps_the_table P hS) hr n n' hn hn' hA2 hA2' h

/-- **5. Control: a way meeting its reverse as minus itself is not enough.** -/
theorem control_a_table_the_common_knock_keeps_in_which_each_way_meets_its_reverse_as_minus_itself_and_the_reverse_still_does_not_turn_every_reading_over :
    let Q : UWay → UWay → ℤ := fun w v =>
      if w.1 = v.1 then (if v = w then 2 else if v = oppU w then -2 else 1) else 0
    (∀ w v, Q (knockU w) (knockU v) = Q w v) ∧ (∀ w v, Q w v = Q v w) ∧
      (∀ w, Q (oppU w) w = -Q w w) ∧
      Q (oppU (true, false, false)) (knockU (true, false, false)) ≠
        -Q (true, false, false) (knockU (true, false, false)) ∧
      Q (true, false, false) (knockU (true, false, false)) +
        Q (oppU (true, false, false)) (knockU (true, false, false)) ≠ 0 := by
  intro Q
  refine ⟨fun w v => ?_, fun w v => ?_, fun w => ?_, by decide, by decide⟩
  · obtain ⟨a, b, c⟩ := w
    obtain ⟨a', b', c'⟩ := v
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide
  · obtain ⟨a, b, c⟩ := w
    obtain ⟨a', b', c'⟩ := v
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide
  · obtain ⟨a, b, c⟩ := w
    cases a <;> cases b <;> cases c <;> decide

end APFPaper5.K3.TheThreeReadings

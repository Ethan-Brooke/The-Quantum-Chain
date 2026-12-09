/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K3_by_the_rulings_on_a_way_once_fully_round_where_two_ways_meet_the_reverse_counts_as_the_way_with_its_sign_turned_so_a_way_held_with_its_reverse_is_unseen_by_every_count
title: By the rulings on a way once fully round, where two ways meet the reverse counts as the way with its sign
 turned; so a way held with its reverse is unseen by every count
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 16:05 Pacific: "derive it", of the reading that
 the reverse carries minus the number. A direction; not a ruling. Rulings used, by the records on file: 19
 November 05:17 HST, recorded by the pull-back seat, where two ways meet a way that has carried what is held
 once fully round counts as the reverse of the same way that has not (scope: ways that keep no record);
 record 104, 3 December 18:14 Pacific, a held side turned over and brought back by carrying on the same turn
 is the same with a sign turned; 20 November 13:10 HST, numbers multiply along a way and add where ways meet;
 30 November 16:53, the meeting of two ways at one place is a hold of their joint and keeps no record, so a
 count at a meeting is of ways in the scope of the first ruling. Imported: row 367 (pass 368).
status: PROVED, of Sib's SUPPLIED tallies. The two rulings on a way once fully round enter as hypotheses
 (h0517, h104). CORRECTED 2026-12-04 by row 369 (pass 370), on the author's word of 16:16: the setting used
 here as h104, record 104 at four quarter turns with the sign kept apart from the knock, is WITHDRAWN. Record
 104's own picture brings the side, the line, back at two quarter turns with the arrow reversed; row 369 sets it
 there, and shows that at four, with the knock as the turn, every count would be nought. The theorems below stay
 true as stated, of their hypotheses. Kept reading: a held way with its sign turned is tallied as minus its
 tally (20 November 13:10). No new ruling.
statement: in words.
 1. (the_reverses_number_is_minus_the_ways_number) The number of a unit way's reverse is minus its number,
    part by part.
 2. (a_unit_way_is_fixed_by_its_number) Two unit ways with one number are one. So the reverse is the one unit
    way that carries minus the number.
 3. (two_quarter_turns_turn_a_way_over_to_its_reverse_and_four_bring_it_back) Knocked twice a way is its
    reverse; knocked four times it is on the same side again.
 4. (where_a_way_once_fully_round_counts_as_its_reverse_and_is_the_same_with_a_sign_turned_the_reverse_turns_every_reading_over)
    Where a way once fully round counts as its reverse, and is the same with a sign turned, the reverse turns
    every reading over: the count of the reverse against any way is minus the count of the way.
 5. (so_a_way_held_with_its_reverse_is_unseen_by_every_count) So a tally of a way with its reverse scores
    nothing against any tally.
 6. (so_where_the_common_knock_keeps_the_score_a_realized_tally_is_its_number) With row 367's first condition,
    two tallies A2 realizes for that score with one number are one. The second condition of row 366 is no
    longer taken; it is statement 4.
 7. (the_oriented_count_meets_both_rulings) The overlap, the outputs read alike less the outputs read unlike,
    meets both rulings: they are not empty.
 8. (control_the_agreement_count_meets_them_for_no_reading_of_once_fully_round) Control: the agreement count,
    the outputs read alike alone, meets them for no tally of a way once fully round that is the way with a
    sign turned.
note: What it shows. The sign the oriented count needs is on file. Ways came back reversed once fully round
 (19 November); a held side comes back the same with a sign turned (record 104). Where two ways meet, the
 reverse counts as the way with its sign turned; with numbers multiplying along a way and adding where ways
 meet, that is minus the way's count against everything. For the setting of record 104 and the law of crossing
 on what the side reads, see row 369, which corrects this file's setting. The sign is held and not recorded (19
 November 22:39 HST). No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K3_where_every_hold_keeps_the_score_the_common_knock_keeps_the_table_and_a_way_meeting_its_reverse_alone_does_not_give_that_the_reverse_turns_every_reading_over

set_option autoImplicit false

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFPaper5.K3.TheThreeReadings

namespace APFPaper5.K3.ReverseIsSignTurned

/-- **1. The number of a unit way's reverse is minus its number, part by part.** -/
theorem the_reverses_number_is_minus_the_ways_number (w : UWay) :
    (numU (oppU w)).r = -(numU w).r ∧ (numU (oppU w)).x = -(numU w).x ∧
      (numU (oppU w)).y = -(numU w).y ∧ (numU (oppU w)).z = -(numU w).z := by
  obtain ⟨a, b, c⟩ := w
  cases a <;> cases b <;> cases c <;> simp [numU, oppU, signZ]

/-- **2. Two unit ways with one number are one.** -/
theorem a_unit_way_is_fixed_by_its_number (v w : UWay) (h : numU v = numU w) : v = w := by
  rw [Num4.ext_iff] at h
  obtain ⟨a, b, c⟩ := v
  obtain ⟨a', b', c'⟩ := w
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp [numU, signZ] at h ⊢

/-- **3. Knocked twice a way is its reverse; knocked four times it is on the same side again.** -/
theorem two_quarter_turns_turn_a_way_over_to_its_reverse_and_four_bring_it_back (w : UWay) :
    knockU (knockU w) = oppU w ∧ knockU (knockU (knockU (knockU w))) = w := by
  obtain ⟨a, b, c⟩ := w
  cases a <;> cases b <;> cases c <;> decide

/-- A score against a one-way tally of a way with its sign turned. -/
private theorem score_of_minus_one_way (P : UWay → UWay → ℤ) (a : UWay) (m : Tally) :
    ∑ v, ∑ v', (fun u => -single a u) v * P v v' * m v' = -∑ v', P a v' * m v' := by
  simp [single, Finset.sum_neg_distrib]

/-- A score against the tally of one way. -/
private theorem score_of_one_way (P : UWay → UWay → ℤ) (a : UWay) (m : Tally) :
    ∑ v, ∑ v', single a v * P v v' * m v' = ∑ v', P a v' * m v' := by
  simp [single]

/-- **4. Where a way once fully round counts as its reverse, and is the same with a sign turned, the reverse
turns every reading over.** -/
theorem where_a_way_once_fully_round_counts_as_its_reverse_and_is_the_same_with_a_sign_turned_the_reverse_turns_every_reading_over
    (P : UWay → UWay → ℤ) (rnd : UWay → Tally)
    (h104 : ∀ w, rnd w = fun u => -single (knockU (knockU (knockU (knockU w)))) u)
    (h0517 : ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', rnd w v * P v v' * m v' = ∑ v, ∑ v', single (oppU w) v * P v v' * m v')
    (w v : UWay) : P (oppU w) v = -P w v := by
  have e := h0517 w (single v)
  rw [h104, (two_quarter_turns_turn_a_way_over_to_its_reverse_and_four_bring_it_back w).2,
    score_of_minus_one_way, score_of_one_way] at e
  simp [single] at e
  exact e.symm

/-- **5. So a tally of a way with its reverse scores nothing against any tally.** -/
theorem so_a_way_held_with_its_reverse_is_unseen_by_every_count
    (P : UWay → UWay → ℤ) (rnd : UWay → Tally)
    (h104 : ∀ w, rnd w = fun u => -single (knockU (knockU (knockU (knockU w)))) u)
    (h0517 : ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', rnd w v * P v v' * m v' = ∑ v, ∑ v', single (oppU w) v * P v v' * m v')
    (w : UWay) (m : Tally) :
    ∑ v, ∑ v', (single w v + single (oppU w) v) * P v v' * m v' = 0 := by
  have hr := where_a_way_once_fully_round_counts_as_its_reverse_and_is_the_same_with_a_sign_turned_the_reverse_turns_every_reading_over
    P rnd h104 h0517 w
  simp only [add_mul, Finset.sum_add_distrib, score_of_one_way, hr, neg_mul, Finset.sum_neg_distrib,
    add_neg_cancel]

/-- **6. With the common knock keeping the score, a realized tally is its number.** -/
theorem so_where_the_common_knock_keeps_the_score_a_realized_tally_is_its_number
    (P : UWay → UWay → ℤ) (rnd : UWay → Tally)
    (hS : ∀ n m : Tally,
      ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v')
    (h104 : ∀ w, rnd w = fun u => -single (knockU (knockU (knockU (knockU w)))) u)
    (h0517 : ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', rnd w v * P v v' * m v' = ∑ v, ∑ v', single (oppU w) v * P v v' * m v')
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
    (fun w hd => where_a_way_once_fully_round_counts_as_its_reverse_and_is_the_same_with_a_sign_turned_the_reverse_turns_every_reading_over
      P rnd h104 h0517 w (hd, false, false))
    n n' hn hn' hA2 hA2' h

/-- **7. The overlap meets both rulings: they are not empty.** -/
theorem the_oriented_count_meets_both_rulings :
    ∃ rnd : UWay → Tally,
      (∀ w, rnd w = fun u => -single (knockU (knockU (knockU (knockU w)))) u) ∧
      (∀ (w : UWay) (m : Tally),
        ∑ v, ∑ v', rnd w v * overlapU v v' * m v' = ∑ v, ∑ v', single (oppU w) v * overlapU v v' * m v') := by
  refine ⟨fun w u => -single (knockU (knockU (knockU (knockU w)))) u, fun _ => rfl, fun w m => ?_⟩
  beta_reduce
  rw [(two_quarter_turns_turn_a_way_over_to_its_reverse_and_four_bring_it_back w).2, score_of_minus_one_way,
    score_of_one_way, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun v' _ => ?_)
  have e : overlapU (oppU w) v' = -overlapU w v' := by
    obtain ⟨a, b, c⟩ := w
    obtain ⟨a', b', c'⟩ := v'
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide
  rw [e, neg_mul]

/-- **8. Control: the agreement count meets the two rulings for no tally of a way once fully round.** -/
theorem control_the_agreement_count_meets_them_for_no_reading_of_once_fully_round :
    ¬ ∃ rnd : UWay → Tally,
      (∀ w, rnd w = fun u => -single (knockU (knockU (knockU (knockU w)))) u) ∧
      (∀ (w : UWay) (m : Tally),
        ∑ v, ∑ v', rnd w v * agreeU v v' * m v' = ∑ v, ∑ v', single (oppU w) v * agreeU v v' * m v') := by
  rintro ⟨rnd, h104, h0517⟩
  have e := where_a_way_once_fully_round_counts_as_its_reverse_and_is_the_same_with_a_sign_turned_the_reverse_turns_every_reading_over
    agreeU rnd h104 h0517 (true, false, false) (true, false, false)
  revert e
  decide

end APFPaper5.K3.ReverseIsSignTurned

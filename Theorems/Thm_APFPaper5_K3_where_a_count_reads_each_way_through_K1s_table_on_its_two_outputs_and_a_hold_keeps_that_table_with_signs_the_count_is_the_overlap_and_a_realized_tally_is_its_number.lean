/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K3_where_a_count_reads_each_way_through_K1s_table_on_its_two_outputs_and_a_hold_keeps_that_table_with_signs_the_count_is_the_overlap_and_a_realized_tally_is_its_number
title: Where a count reads each way through K1's table on its two outputs, and a hold keeps that table with signs,
 the count is the overlap, and a realized tally is its number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 19:30 Pacific: "Proceed", after lead L13 and its call
 (NOTE pass 376, section 2). A direction; read here as the go-ahead for the work, not as a ruling on the call.
 Rulings used, by the records on file: 16 November 16:41 HST (a hold keeps K1's table), entering here read with
 orientation as a named hypothesis (hor); 20 November 17:50 HST; record 109, call 1 (a place's own distinctions are
 its two outputs). Rows 368, 369 and 385. Sib's tallies of 1 December.
status: PROVED, of Sib's SUPPLIED tallies, on named hypotheses: (hsym) K1's table on the two outputs is the same in
 either order; (hor) the knock keeps it with the sign of the output it turns over, 16:41 read with orientation;
 (hA2, hA2') A2 realizes the cheapest tally doing the job. The count on ways is taken to be read through that table:
 each way's two outputs as signs, the table between them, nought across headings. That is this seat's reading, put
 for the author with the call of NOTE pass 376.
statement: in words.
 1. (a_table_on_two_outputs_the_same_in_either_order_that_the_knock_keeps_with_signs_is_a_multiple_of_one) Such a
    table is a multiple of the table that gives an output with itself one and two outputs nought.
 2. (so_the_count_it_gives_on_ways_is_that_multiple_of_the_overlap) The count it gives on ways is that multiple of
    the overlap.
 3. (so_the_knock_keeps_the_count_and_the_reverse_turns_it_over) So the knock keeps the count, and the reverse
    turns every reading of it over.
 4. (so_a_realized_tally_is_its_number_with_A2_alone_left) So, by row 368 statement 4 and row 385, two tallies A2
    realizes for that count with one number are one. Record 104 and calls 2 and 3 are not used.
 5. (the_overlaps_own_table_meets_both_hypotheses) The overlap's own table meets both hypotheses: they are not empty.
note: What it shows. With 16:41 read with orientation, and the count read through K1's table on the two outputs,
 the count is the overlap up to scale. Premises 3 and 4 of BASIS version 1 then go: hS by row 385, and record 104
 with calls 2 and 3 because the overlap turns over under the reverse by itself. In their place stand 16:41 read with
 orientation, the table the same in either order, and the count read through the table. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K3_the_score_is_kept_by_the_knock_exactly_when_the_table_is_so_premise_hS_is_the_ruling_on_holds_and_on_two_outputs_a_hold_must_carry_the_sign_of_what_it_turns_over
import Theorems.Thm_APFPaper5_K3_record_104_set_at_the_half_turn_two_quarter_turns_of_a_held_way_count_as_the_way_with_its_sign_turned_just_when_the_reverse_turns_every_reading_over_and_four_count_nothing

set_option autoImplicit false

open APFSib.UnitWays APFMark.Inside APFPaper5.K3.TheThreeReadings APFPaper5.K3.TheKnockKeepsTheScore

namespace APFPaper5.K3.TheCountIsTheOverlap

/-- **1. A table on two outputs, the same in either order, that the knock keeps with signs, is a multiple of
one.** -/
theorem a_table_on_two_outputs_the_same_in_either_order_that_the_knock_keeps_with_signs_is_a_multiple_of_one
    (G : Bool → Bool → ℤ) (hsym : ∀ a b, G a b = G b a)
    (hor : ∀ a b : Bool, G (Equiv.swap true false a) (Equiv.swap true false b) * (if a then -1 else 1) *
        (if b then -1 else 1) = G a b) :
    ∀ a b, G a b = G true true * (if a = b then 1 else 0) := by
  have e1 := hor true true
  have e2 := hor true false
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, if_true, Bool.false_eq_true, if_false] at e1 e2
  have h3 := hsym true false
  intro a b
  cases a <;> cases b <;> simp <;> linarith

/-- **2. The count it gives on ways is that multiple of the overlap.** -/
theorem so_the_count_it_gives_on_ways_is_that_multiple_of_the_overlap
    (G : Bool → Bool → ℤ) (hsym : ∀ a b, G a b = G b a)
    (hor : ∀ a b : Bool, G (Equiv.swap true false a) (Equiv.swap true false b) * (if a then -1 else 1) *
        (if b then -1 else 1) = G a b) (w w' : UWay) :
    (if w.1 = w'.1 then
        ∑ i : Bool, ∑ j : Bool, signZ (if i then w.2.1 else w.2.2) * G i j * signZ (if j then w'.2.1 else w'.2.2)
      else 0) = G true true * overlapU w w' := by
  have hG := a_table_on_two_outputs_the_same_in_either_order_that_the_knock_keeps_with_signs_is_a_multiple_of_one
    G hsym hor
  have e1 : G true false = 0 := by simpa using hG true false
  have e2 : G false true = 0 := by simpa using hG false true
  have e3 : G false false = G true true := by simpa using hG false false
  simp only [Fintype.sum_bool, overlapU, if_true, Bool.false_eq_true, if_false, e1, e2, e3]
  split_ifs <;> ring

/-- **3. So the knock keeps the count, and the reverse turns every reading of it over.** -/
theorem so_the_knock_keeps_the_count_and_the_reverse_turns_it_over (c : ℤ) :
    (∀ w w', c * overlapU (knockU w) (knockU w') = c * overlapU w w') ∧
      ∀ w v, c * overlapU (oppU w) v = -(c * overlapU w v) := by
  have hk : ∀ w w', overlapU (knockU w) (knockU w') = overlapU w w' := by decide
  have hr : ∀ w v, overlapU (oppU w) v = -overlapU w v := by decide
  exact ⟨fun w w' => by rw [hk], fun w v => by rw [hr, mul_neg]⟩

/-- **4. So a realized tally is its number, with A2 alone left.** -/
theorem so_a_realized_tally_is_its_number_with_A2_alone_left
    (G : Bool → Bool → ℤ) (hsym : ∀ a b, G a b = G b a)
    (hor : ∀ a b : Bool, G (Equiv.swap true false a) (Equiv.swap true false b) * (if a then -1 else 1) *
        (if b then -1 else 1) = G a b)
    (P : UWay → UWay → ℤ)
    (hP : ∀ w w', P w w' = if w.1 = w'.1 then
        ∑ i : Bool, ∑ j : Bool, signZ (if i then w.2.1 else w.2.2) * G i j * signZ (if j then w'.2.1 else w'.2.2)
      else 0)
    (n n' : Tally) (hn : ∀ w, 0 ≤ n w) (hn' : ∀ w, 0 ≤ n' w)
    (hA2 : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') = (fun m : Tally => ∑ w, ∑ w', n w * P w w' * m w') →
      ∑ w, n w ≤ ∑ w, k w)
    (hA2' : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') = (fun m : Tally => ∑ w, ∑ w', n' w * P w w' * m w') →
      ∑ w, n' w ≤ ∑ w, k w)
    (h : numT n = numT n') : n = n' := by
  have hc : ∀ w w', P w w' = G true true * overlapU w w' := fun w w' => by
    rw [hP]; exact so_the_count_it_gives_on_ways_is_that_multiple_of_the_overlap G hsym hor w w'
  obtain ⟨hk, hr⟩ := so_the_knock_keeps_the_count_and_the_reverse_turns_it_over (G true true)
  have hkP : ∀ w w', P (knockU w) (knockU w') = P w w' := fun w w' => by rw [hc, hc, hk]
  have hrP : ∀ (w : UWay) (hd : Bool), P (oppU w) (hd, false, false) = -P w (hd, false, false) :=
    fun w hd => by rw [hc, hc, hr]
  exact so_where_the_common_knock_keeps_the_score_and_the_reverse_carries_minus_the_number_a_realized_tally_is_its_number
    P (where_the_knock_keeps_the_table_it_keeps_the_score P hkP) hrP n n' hn hn' hA2 hA2' h

/-- **5. The overlap's own table meets both hypotheses.** -/
theorem the_overlaps_own_table_meets_both_hypotheses :
    (∀ a b : Bool, (if a = b then (1 : ℤ) else 0) = (if b = a then 1 else 0)) ∧
      ∀ a b : Bool, (if Equiv.swap true false a = Equiv.swap true false b then (1 : ℤ) else 0) *
        (if a then -1 else 1) * (if b then -1 else 1) = (if a = b then 1 else 0) := by
  constructor <;> intro a b <;> cases a <;> cases b <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

end APFPaper5.K3.TheCountIsTheOverlap

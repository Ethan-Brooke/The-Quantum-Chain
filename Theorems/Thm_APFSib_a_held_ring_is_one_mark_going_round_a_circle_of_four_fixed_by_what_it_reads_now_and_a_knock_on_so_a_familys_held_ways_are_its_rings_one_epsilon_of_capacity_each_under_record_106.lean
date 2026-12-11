/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_a_held_ring_is_one_mark_going_round_a_circle_of_four_fixed_by_what_it_reads_now_and_a_knock_on_so_a_familys_held_ways_are_its_rings_one_epsilon_of_capacity_each_under_record_106
title: A held ring is one mark going round a circle of four, fixed by what it reads now and a knock on; so a
 family's held ways are its rings, one epsilon of capacity each under record 106
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 14:55 Pacific: "would each epsilon hold their own
 ring? is this the fundamental aspect of the occupant?"; and at 14:58, to this seat's answer: "lets derive it".
 A question and a direction; not rulings. Read for it: FOUNDATION_INPUTS revision 2026-11-28.1, B04, B06 and
 the basement block ("A held state is a mark that re-enters."); the builder's record 106 (the author, 4
 December 13:19: each held way uses epsilon of its context's capacity, not a charge on the bill); record 115,
 call 19 (held is settled); record 112 (an output's record is kept when it is drawn). On file and used: the
 builder's row 415, statement 1; row 353; this seat's rows 418 and 419. On file and NOT repeated here: that a
 tally held in one context is at most capacity over epsilon (this seat's file of 4 December,
 APFSib.TallyUnderRecord106, statement 1), and the builder's file of that day on a room of N held ways.
status: PROVED, of the definitions on file, from the named hypotheses of each statement. No definition is
 added. Statement 7 carries record 106 as a named hypothesis: it is a ruling and is not derived here.
statement: in words. The first output of a ring is its mark 3; the second is its mark 7.
 1. A held ring is fixed by what its first output reads now and after one knock.
 2. Every pair of such readings is had by exactly one held ring.
 3. At every knock the second output of a held ring reads what the first read one knock before.
 4. Round a held ring the first output reads, in turn, itself, the second turned over, itself turned over,
    and the second; the fourth knock brings the ring back.
 5. The side of a held ring is whether its first output turns over at the next knock.
 6. Control: one reading at one time does not fix a held ring. Two held rings read alike at the first output.
 7. A family on the ring holds on each heading one way for each member; so its ways are its rings, two a
    member.
 8. So where each held way uses epsilon of the capacity (record 106), a family held in one context has at most
    capacity over epsilon rings, and twice the size of each part of its number is at most that.
note: What it shows. A held ring's two outputs are not two things held side by side. They are one mark read a
 knock apart (statements 1 to 4), and the ring's side is which way that mark is about to go (statement 5).
 So "a held state is a mark that re-enters", the basement's sentence, is met by the ring with one mark, and
 a unit way, a heading and a held ring (row 419), is one such mark on a heading. With record 106 that is one
 epsilon of capacity for one held ring (statements 7 and 8). WHAT IT DOES NOT SHOW. That a held mark uses
 capacity at all: B06's bound is said of the family the occupant draws, and a held mark is not drawn. That
 step is record 106, a ruling. That the capacity's epsilon is the bill's epsilon: the builder's reading in
 record 106, not ruled. That every ring at a place is held: the builder's call 26. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_eight_choices_a_way_is_a_heading_and_a_held_ring_its_outputs_are_forced_up_to_sign_and_order_and_a_familys_order_and_pairing_are_unread_by_its_tally
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.OneMarkARing

open LawsOfForm APFPaper6.TurnRule3 APFSib.UnitWays APFOne.FamilyOnTheRing APFSib.TallyThm
open APFPaper5.K1.SideAndRing (held knock)

/-- **1. A held ring is fixed by what its first output reads now and after one knock.** -/
theorem a_held_ring_is_fixed_by_what_its_first_output_reads_now_and_after_one_knock
    (z z' : APFPaper5.K1.SideAndRing.St) (hz : held z) (hz' : held z')
    (h0 : z.2 3 = z'.2 3) (h1 : (knock z).2 3 = (knock z').2 3) : z = z' := by
  obtain ⟨_, e3, _⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  obtain ⟨_, e3', _⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z' hz'
  rw [e3, e3'] at h1
  have h7 : z.2 7 = z'.2 7 := by simpa using h1
  exact (APFSib.TheEightChoices.each_pair_of_outputs_is_held_by_exactly_one_held_ring (z.2 3) (z.2 7)).unique
    ⟨hz, rfl, rfl⟩ ⟨hz', h0.symm, h7.symm⟩

/-- **2. Every pair of readings of the first output, now and after one knock, is had by exactly one held
ring.** -/
theorem every_pair_of_readings_of_the_first_output_now_and_after_one_knock_is_had_by_exactly_one_held_ring
    (p q : Bool) : ∃! z : APFPaper5.K1.SideAndRing.St, held z ∧ z.2 3 = p ∧ (knock z).2 3 = q := by
  obtain ⟨z, ⟨hz, h3, h7⟩, uniq⟩ :=
    APFSib.TheEightChoices.each_pair_of_outputs_is_held_by_exactly_one_held_ring p (!q)
  refine ⟨z, ⟨hz, h3, ?_⟩, ?_⟩
  · rw [(APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).2.1,
      h7]
    simp
  · rintro y ⟨hy, y3, y1⟩
    refine uniq y ⟨hy, y3, ?_⟩
    rw [(APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter y hy).2.1]
      at y1
    rw [← y1]
    simp

/-- **3. At every knock the second output of a held ring reads what the first read one knock before.** -/
theorem at_every_knock_the_second_output_of_a_held_ring_reads_what_the_first_read_one_knock_before
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) (k : ℕ) :
    held (knock^[k] z) ∧ (knock^[k + 1] z).2 7 = (knock^[k] z).2 3 := by
  have hk : ∀ n : ℕ, held (knock^[n] z) := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ ih).1
  refine ⟨hk k, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (hk k)).2.2

/-- **4. Round a held ring the first output reads, in turn, itself, the second turned over, itself turned
over, and the second; and the fourth knock brings the ring back.** -/
theorem round_a_held_ring_the_first_output_reads_itself_the_second_turned_over_itself_turned_over_and_the_second_and_the_fourth_knock_brings_the_ring_back
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) :
    (knock z).2 3 = !(z.2 7) ∧ (knock (knock z)).2 3 = !(z.2 3) ∧ (knock (knock (knock z))).2 3 = z.2 7 ∧
      knock (knock (knock (knock z))) = z := by
  obtain ⟨_, a3, _⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  obtain ⟨h2, b3, b7⟩ := APFSib.OnTheRing.a_held_ring_knocked_twice_is_held_with_both_outputs_turned_over z hz
  obtain ⟨h3, c3, c7⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h2
  obtain ⟨h4, d3, d7⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h3
  have c3' : (knock (knock (knock z))).2 3 = z.2 7 := by
    rw [c3, b7]
    simp
  have c7' : (knock (knock (knock z))).2 7 = !(z.2 3) := by rw [c7, b3]
  have d3' : (knock (knock (knock (knock z)))).2 3 = z.2 3 := by
    rw [d3, c7']
    simp
  have d7' : (knock (knock (knock (knock z)))).2 7 = z.2 7 := by rw [d7, c3']
  exact ⟨a3, b3, c3',
    (APFSib.TheEightChoices.each_pair_of_outputs_is_held_by_exactly_one_held_ring (z.2 3) (z.2 7)).unique
      ⟨h4, d3', d7'⟩ ⟨hz, rfl, rfl⟩⟩

/-- **5. The side of a held ring is whether its first output turns over at the next knock.** -/
theorem the_side_of_a_held_ring_is_whether_its_first_output_turns_over_at_the_next_knock
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) : z.1 = true ↔ (knock z).2 3 = !(z.2 3) := by
  have hs := APFPaper5.K1.SettledByTwoOutputs.the_input_of_a_settled_state_is_whether_its_two_outputs_read_alike
    z.1 z.2 hz
  rw [(APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).2.1, hs]
  generalize z.2 3 = a
  generalize z.2 7 = b
  cases a <;> cases b <;> simp

/-- **6. Control: one reading at one time does not fix a held ring.** -/
theorem control_two_held_rings_read_alike_at_the_first_output_and_are_not_one (p : Bool) :
    ∃ z z' : APFPaper5.K1.SideAndRing.St, held z ∧ held z' ∧ z.2 3 = p ∧ z'.2 3 = p ∧ z ≠ z' := by
  obtain ⟨z, ⟨hz, h3, h7⟩, _⟩ :=
    APFSib.TheEightChoices.each_pair_of_outputs_is_held_by_exactly_one_held_ring p false
  obtain ⟨z', ⟨hz', h3', h7'⟩, _⟩ :=
    APFSib.TheEightChoices.each_pair_of_outputs_is_held_by_exactly_one_held_ring p true
  refine ⟨z, z', hz, hz', h3, h3', fun h => ?_⟩
  rw [h, h7'] at h7
  exact Bool.noConfusion h7

/-- **7. A family on the ring holds on each heading one way for each member; so its ways are its rings, two a
member.** -/
theorem a_family_on_the_ring_holds_on_each_heading_one_way_for_each_member_so_its_ways_are_its_rings
    (fam : Family) :
    countOn true (tallyOf fam) = (fam.length : ℤ) ∧ countOn false (tallyOf fam) = (fam.length : ℤ) ∧
      countOn true (tallyOf fam) + countOn false (tallyOf fam) = 2 * (fam.length : ℤ) := by
  have cadd : ∀ (h : Bool) (n m : Tally), countOn h (n + m) = countOn h n + countOn h m := by
    intro h n m
    unfold countOn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have cw : ∀ (h : Bool) (c : Ctx2), countOn h (waysOf c) = 1 := by
    intro h c
    have e : waysOf c = single (true, c.1.2 3, c.1.2 7) + single (false, c.2.2 3, c.2.2 7) := rfl
    rw [e, cadd,
      APFSib.TalliesBelowNought.the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other,
      APFSib.TalliesBelowNought.the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other]
    cases h <;> simp
  have clen : ∀ (h : Bool) (L : Family), countOn h (tallyOf L) = (L.length : ℤ) := by
    intro h L
    induction L with
    | nil => simp [tallyOf, countOn]
    | cons c L ih =>
      have e : tallyOf (c :: L) = waysOf c + tallyOf L := by simp [tallyOf]
      rw [e, cadd, cw, ih, List.length_cons]
      push_cast
      ring
  refine ⟨clen true fam, clen false fam, ?_⟩
  rw [clen, clen]
  ring

/-- **8. So where each held way uses epsilon of the capacity (record 106), a family held in one context has at
most capacity over epsilon rings, and twice the size of each part of its number is at most that.** -/
theorem where_each_held_way_uses_epsilon_of_the_capacity_a_family_in_one_context_has_at_most_capacity_over_epsilon_rings_and_twice_each_part_of_its_number_is_at_most_that
    (cap eps : ℕ) (heps : 0 < eps) (fam : Family) (h : (2 * fam.length) * eps ≤ cap) :
    2 * fam.length ≤ cap / eps ∧
      2 * |(numT (tallyOf fam)).r| ≤ ((cap / eps : ℕ) : ℤ) ∧
      2 * |(numT (tallyOf fam)).x| ≤ ((cap / eps : ℕ) : ℤ) ∧
      2 * |(numT (tallyOf fam)).y| ≤ ((cap / eps : ℕ) : ℤ) ∧
      2 * |(numT (tallyOf fam)).z| ≤ ((cap / eps : ℕ) : ℤ) := by
  have hN : 2 * fam.length ≤ cap / eps := (Nat.le_div_iff_mul_le heps).mpr h
  have hNz : 2 * (fam.length : ℤ) ≤ ((cap / eps : ℕ) : ℤ) := by exact_mod_cast hN
  obtain ⟨⟨_, r1, r2⟩, ⟨_, x1, x2⟩, ⟨_, y1, y2⟩, ⟨_, z1, z2⟩⟩ :=
    (APFSib.OnTheRing.on_the_ring_a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity
      fam.length (numT (tallyOf fam))).1 ⟨fam, rfl, rfl⟩
  have ar := abs_le.mpr ⟨r1, r2⟩
  have ax := abs_le.mpr ⟨x1, x2⟩
  have ay := abs_le.mpr ⟨y1, y2⟩
  have az := abs_le.mpr ⟨z1, z2⟩
  exact ⟨hN, by linarith, by linarith, by linarith, by linarith⟩

end APFSib.OneMarkARing

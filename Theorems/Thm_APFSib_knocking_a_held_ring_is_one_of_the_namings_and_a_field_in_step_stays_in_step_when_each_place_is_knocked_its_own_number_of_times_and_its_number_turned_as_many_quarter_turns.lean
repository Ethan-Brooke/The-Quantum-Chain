/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_knocking_a_held_ring_is_one_of_the_namings_and_a_field_in_step_stays_in_step_when_each_place_is_knocked_its_own_number_of_times_and_its_number_turned_as_many_quarter_turns
title: Knocking a held ring is one of the namings; and a field in step with a field of families stays in step
 when each place is knocked its own number of times and its number is turned as many quarter turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 15:09 Pacific: "A held ring is fixed by one mark
 read twice: what its first output reads now, and what it reads after one knock. - is this seed of gaUGE?"; and
 at 15:12, "proceed", to this seat's Next line: type the two missing joins on the ring itself. A question and
 a direction; not rulings. On file and used: the builder's row 415, statements 1, 3 and 8; this seat's row
 412, statement 4; row 418, statement 14; row 419, statement 6. Looked at first: this seat's file of 27
 November on ticks through links; the builder's row 420 and this seat's file of today on the labelling; the
 file of 26 November on two modulators in the world of marks (the carrier's records see only the difference
 of the two counts), which is off the chain since record 117.
status: PROVED, of the definitions on file, from the named hypotheses of each statement. No definition is
 added.
statement: in words.
 1. A held ring knocked reads, by marks 3 and 7, what the ring reads by marks 6 and 3. Knocked twice, what it
    reads by marks 2 and 6. Knocked three times, what it reads by marks 7 and 2.
 2. So the tally of a family of held rings, all knocked, is the family's tally read by marks 6 and 3.
 3. A held ring knocked any number of times is held.
 4. The field's end, place by place: with every ring held, a field of the grid's numbers in step with a field
    of families stays in step when each place is knocked its own number of times and the grid's number there
    is turned in place by the unit as many times.
note: What it shows. The knock is not a step apart from the namings: knocking every ring at a place is
 reading the place by another pair of marks, one of the four that keep the sense (statements 1 and 2). By the
 files on the labelling, no end at a place tells that naming from the one of record. And the field's end is
 said one place at a time, so it holds with a different count of knocks at every place (statement 4). WHAT IT
 DOES NOT SHOW. Anything that joins one place to the next: no link is typed or derived here. That the turn
 is a full circle and not four steps. That this is a gauge group, or the gauge group of the papers. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_eight_choices_a_way_is_a_heading_and_a_held_ring_its_outputs_are_forced_up_to_sign_and_order_and_a_familys_order_and_pairing_are_unread_by_its_tally
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheKnockIsANaming

open LawsOfForm APFPaper6.TurnRule3 APFSib.UnitWays APFOne.FamilyOnTheRing APFSib.TallyThm
open APFPaper5.K1.SideAndRing (held knock)

/-- **1. A held ring knocked reads, by marks 3 and 7, what the ring reads by marks 6 and 3; knocked twice, by
marks 2 and 6; knocked three times, by marks 7 and 2.** -/
theorem a_held_ring_knocked_reads_by_marks_3_and_7_what_the_ring_reads_by_marks_6_and_3_knocked_twice_by_marks_2_and_6_and_three_times_by_marks_7_and_2
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) :
    ((knock z).2 3 = z.2 6 ∧ (knock z).2 7 = z.2 3) ∧
      ((knock (knock z)).2 3 = z.2 2 ∧ (knock (knock z)).2 7 = z.2 6) ∧
      ((knock (knock (knock z))).2 3 = z.2 7 ∧ (knock (knock (knock z))).2 7 = z.2 2) := by
  obtain ⟨_, a3, a7⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  obtain ⟨h2, b3, b7⟩ := APFSib.OnTheRing.a_held_ring_knocked_twice_is_held_with_both_outputs_turned_over z hz
  obtain ⟨_, c3, c7⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h2
  obtain ⟨t2, t6⟩ :=
    APFSib.TheEightChoices.on_a_held_ring_mark_2_is_mark_3_turned_over_and_mark_6_is_mark_7_turned_over z hz
  refine ⟨⟨?_, a7⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [a3, t6]
  · rw [b3, t2]
  · rw [b7, t6]
  · rw [c3, b7]
    simp
  · rw [c7, b3, t2]

/-- **2. So the tally of a family of held rings, all knocked, is the family's tally read by marks 6 and
3.** -/
theorem the_tally_of_a_family_of_held_rings_all_knocked_is_the_familys_tally_read_by_marks_6_and_3
    (fam : Family) (hs : ∀ c ∈ fam, held c.1 ∧ held c.2) :
    tallyOf (fam.map fun c => (knock c.1, knock c.2)) =
      (fam.map fun c =>
        (fun v => single (true, c.1.2 6, c.1.2 3) v + single (false, c.2.2 6, c.2.2 3) v : Tally)).sum := by
  unfold tallyOf
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  obtain ⟨h1, h2⟩ := hs c hc
  obtain ⟨⟨a3, a7⟩, _, _⟩ :=
    a_held_ring_knocked_reads_by_marks_3_and_7_what_the_ring_reads_by_marks_6_and_3_knocked_twice_by_marks_2_and_6_and_three_times_by_marks_7_and_2
      c.1 h1
  obtain ⟨⟨b3, b7⟩, _, _⟩ :=
    a_held_ring_knocked_reads_by_marks_3_and_7_what_the_ring_reads_by_marks_6_and_3_knocked_twice_by_marks_2_and_6_and_three_times_by_marks_7_and_2
      c.2 h2
  funext v
  show single (true, (knock c.1).2 3, (knock c.1).2 7) v + single (false, (knock c.2).2 3, (knock c.2).2 7) v =
    single (true, c.1.2 6, c.1.2 3) v + single (false, c.2.2 6, c.2.2 3) v
  rw [a3, a7, b3, b7]

/-- **3. A held ring knocked any number of times is held.** -/
theorem a_held_ring_knocked_any_number_of_times_is_held
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) (n : ℕ) : held (knock^[n] z) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ ih).1

/-- **4. The field's end, place by place: with every ring held, a field of the grid's numbers in step with a
field of families stays in step when each place is knocked its own number of times and the grid's number
there is turned in place by the unit as many times.** -/
theorem the_fields_end_place_by_place_a_field_in_step_stays_in_step_when_each_place_is_knocked_its_own_number_of_times_and_its_number_is_turned_as_many_quarter_turns
    (F : V3 → Num4) (FF : FamilyField) (g : V3 → ℕ)
    (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) (hF : ∀ p, F p = numT (tallyOf (FF p))) :
    ∀ p, (turnInPlace ⟨0, 1, 0, 0⟩)^[g p] (F p) =
      numT (tallyOf ((FF p).map fun c => (knock^[g p] c.1, knock^[g p] c.2))) := by
  have key : ∀ (n : ℕ) (L : Family), (∀ c ∈ L, held c.1 ∧ held c.2) →
      (∀ c ∈ L.map (fun c : Ctx2 => (knock^[n] c.1, knock^[n] c.2)), held c.1 ∧ held c.2) ∧
        numT (tallyOf (L.map fun c : Ctx2 => (knock^[n] c.1, knock^[n] c.2))) =
          (turnInPlace ⟨0, 1, 0, 0⟩)^[n] (numT (tallyOf L)) := by
    intro n
    induction n with
    | zero =>
      intro L hL
      have e : L.map (fun c : Ctx2 => (knock^[0] c.1, knock^[0] c.2)) = L := by simp
      rw [e]
      exact ⟨hL, rfl⟩
    | succ n ih =>
      intro L hL
      obtain ⟨hh, hn⟩ := ih L hL
      have e : L.map (fun c : Ctx2 => (knock^[n + 1] c.1, knock^[n + 1] c.2)) =
          (L.map fun c : Ctx2 => (knock^[n] c.1, knock^[n] c.2)).map fun c => (knock c.1, knock c.2) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro c _
        simp only [Function.comp_apply, Function.iterate_succ_apply']
      rw [e]
      refine ⟨?_, ?_⟩
      · intro c hc
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        exact ⟨(APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter d.1
            (hh d hd).1).1,
          (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter d.2
            (hh d hd).2).1⟩
      · rw [APFOne.TheFamilyOnTheRing.the_tally_of_a_family_of_held_rings_all_knocked_is_its_tally_knocked _ hh,
          APFSib.AFieldOfFamilies.the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number,
          hn, Function.iterate_succ_apply']
  intro p
  rw [hF p]
  exact ((key (g p) (FF p) (hs p)).2).symm

end APFSib.TheKnockIsANaming

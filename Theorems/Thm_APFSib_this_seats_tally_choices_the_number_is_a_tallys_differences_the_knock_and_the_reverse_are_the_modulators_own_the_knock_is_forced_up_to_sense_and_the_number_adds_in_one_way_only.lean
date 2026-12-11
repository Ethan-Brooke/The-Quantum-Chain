/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_this_seats_tally_choices_the_number_is_a_tallys_differences_the_knock_and_the_reverse_are_the_modulators_own_the_knock_is_forced_up_to_sense_and_the_number_adds_in_one_way_only
title: This seat's tally choices. The number of a tally is its differences in another basis; the knock and the
 reverse on ways are the modulator's own; the knock is forced up to its sense by "done twice it is the
 reverse"; and the number of a tally is the only reading that adds and reads one way as its number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 10:08 Pacific: "Proceed". A direction; not a
 ruling. This seat's Next line of 10:07: "the same question for the rest of my tally choices, starting with
 the reverse and the knock on ways". The builder's NOTE of pass 390 (2026-12-05 10:08), section 5: "is her
 numT a tally's differences, written in another basis? If so, one lemma serves both ends". This seat's half
 of the basis (2026-12-04), section 2: the choices oppU ("It is two knocks"), knockU ("The modulator's
 quarter turn"), knockT and numT ("20 November 13:10 HST: numbers add where ways meet"). Call 2 (record 109,
 yes): "A held way's side is its line (whether its two outputs read alike), its sign is the arrow, and the
 quarter turn is the knock." Record 104: two quarter turns of a held way count as the way with its sign
 turned. ON FILE AND USED AS LEMMAS: the builder's modulator theorem (file of 2026-11-26: with the ring
 settled, one knock is a quarter turn of the two outputs); his rows 353, 354, 366, 367 and 375; his row 406
 (lead L2, statement 3); his file of pass 391 (2026-12-05 10:12), statement 1: two tallies have one number
 exactly when they have one set of differences, which answers his question and is not typed again here;
 this seat's lemmas on the number of a tally (2026-12-01). ON FILE AND SET BESIDE THIS: row 353 (the same
 relation with the terms moved across); row 369, statement 2 (two ways on one line are a way and its
 reverse); this seat's file of 2026-12-03 (a knock of every way of a tally is the common knock of its
 number).
status: PROVED, of SUPPLIED data: this seat's tallies of unit ways, the builder's modulator and his family of
 contexts of two modulators at a point. Nothing is derived from the six inputs.
statement: in words. A tally's differences are, for each way, how often it is held less how often its reverse
 is.
 1. The four parts of a tally's number are the sums and differences of its differences at two ways on each
    heading.
 2. So, with the builder's statement of pass 391, his lemma of lead L2 gives: a count by a table the reverse
    turns over on either way reads a tally only through its number, one way at a time against any tally
    and two at a time.
 3. The reverse of a way is the one other way on its heading and its line.
 4. For a settled modulator on a heading: the way of the knocked modulator is the way knocked, and of the
    modulator knocked twice the way reversed.
 5. A map on ways that keeps the heading and, done twice, is the reverse, is on each heading the knock or
    the knock the other way round.
 6. The ways of a context with both of its settled modulators knocked are its ways knocked.
 7. The tally of a family with both modulators of every settled member knocked is its tally knocked.
 8. A reading of tallies as a whole number that adds is given by what it reads at single ways.
 9. So the number of a tally is the only reading of tallies that adds, part by part, and reads the tally of
    one way as that way's number.
note: What it shows. For the builder's question: statement 1 writes the change of basis out, and his lemma
 serves the family end too (statement 2). For this seat's choices: oppU and knockU are what Spencer-Brown's
 modulator does to its two outputs when settled (statement 4), so they are not chosen once a way is the
 two outputs; knockT is the same said of a family (statements 6 and 7); and numT is fixed by numU and the
 ruling that numbers add where ways meet (statement 9). Statement 5 is the other direction: given the
 reverse, record 104 with call 2 leaves only the knock and the knock the other way round. WHAT IT DOES NOT
 SHOW. That a way is the modulator's two outputs: that is calls 1 and 8. Which of the two senses the knock
 has without the modulator: statement 5 leaves both, and the modulator's sense turns on which output is
 called the first.
 Anything of numU beyond this seat's file on leads L12 and L16. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any
 of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_tallys_number_is_one_exactly_when_its_differences_are_so_the_end_at_a_place_holds_with_the_differences_and_rests_on_no_reading_of_the_outputs_as_signs
import Theorems.Thm_APFPaper6_lead_L2_counts_one_and_two_at_a_time_by_tables_the_reverse_turns_over_read_a_collection_only_through_its_differences_so_call_4s_nothing_more_is_09_43s_said_of_runs
import Theorems.Thm_APFPaper5_K3_where_every_hold_keeps_the_score_the_common_knock_keeps_the_table_and_a_way_meeting_its_reverse_alone_does_not_give_that_the_reverse_turns_every_reading_over
import Theorems.Thm_APFOne_a_family_of_contexts_at_a_point_holds_a_tally_its_number_the_sum_of_its_members_its_order_unread_and_by_B01_with_counts_one_and_two_ways_at_a_time_the_family_is_its_tally
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheTallyChoices

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFSib.TallyThm APFOne.FamilyAtAPoint
  APFPaper5.K3.CountsReadOnlyTheNumber APFPaper5.K3.TheThreeReadings APFPaper5.K1.SettledByTwoOutputs
  APFPaper5.K1.LeastCountTally

/-- **1. The four parts of a tally's number are the sums and differences of its differences at two ways on
each heading.** -/
theorem the_number_of_a_tally_is_its_differences_in_another_basis (n : Tally) :
    (numT n).r = (n (true, false, false) - n (oppU (true, false, false))) +
        (n (true, false, true) - n (oppU (true, false, true))) ∧
      (numT n).x = (n (true, false, false) - n (oppU (true, false, false))) -
        (n (true, false, true) - n (oppU (true, false, true))) ∧
      (numT n).y = (n (false, false, false) - n (oppU (false, false, false))) +
        (n (false, false, true) - n (oppU (false, false, true))) ∧
      (numT n).z = (n (false, false, false) - n (oppU (false, false, false))) -
        (n (false, false, true) - n (oppU (false, false, true))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [numT_r, numT_x, numT_y, numT_z, oppU, Bool.not_false, Bool.not_true] <;> ring

/-- **2. So, with the builder's statement of pass 391, his lemma of lead L2 gives: a count by a table the
reverse turns over on either way reads a tally only through its number.** -/
theorem so_the_builders_lemma_of_lead_L2_gives_that_such_a_count_reads_a_tally_only_through_its_number
    (P : UWay → UWay → ℤ) (h1 : ∀ w w', P (oppU w) w' = -P w w') (h2 : ∀ w w', P w (oppU w') = -P w w')
    (m n n' : Tally) (h : numT n = numT n') :
    ∑ w, ∑ w', n w * P w w' * m w' = ∑ w, ∑ w', n' w * P w w' * m w' ∧
      ∑ w, ∑ w', n w * P w w' * n w' = ∑ w, ∑ w', n' w * P w w' * n' w' :=
  APFPaper6.LeadL2.counts_one_and_two_at_a_time_by_a_table_the_reverse_turns_over_read_a_collection_only_through_its_differences
    oppU crossing_both_outputs_twice_gives_the_way_back P h1 h2 m n n'
    ((APFOne.TheEndByDifferences.two_tallies_have_one_number_exactly_when_they_have_one_set_of_differences n n').1 h)

/-- **3. The reverse of a way is the one other way on its heading and its line.** -/
theorem the_reverse_of_a_way_is_the_one_other_way_on_its_heading_and_its_line :
    ∀ w v : UWay, v.1 = w.1 → decide (v.2.1 = v.2.2) = decide (w.2.1 = w.2.2) → v ≠ w → v = oppU w := by
  decide

/-- **4. For a settled modulator on a heading, the way of the knocked modulator is the way knocked, and of the
modulator knocked twice the way reversed.** -/
theorem a_settled_modulators_knock_is_the_knock_of_its_way_and_twice_it_is_the_reverse (h : Bool)
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    (h, (readsCell (knockIn cellIn z)).2 3, (readsCell (knockIn cellIn z)).2 7) =
        knockU (h, (readsCell z).2 3, (readsCell z).2 7) ∧
      (h, (readsCell (knockIn cellIn (knockIn cellIn z))).2 3,
          (readsCell (knockIn cellIn (knockIn cellIn z))).2 7) =
        oppU (h, (readsCell z).2 3, (readsCell z).2 7) := by
  obtain ⟨h1, a3, a7⟩ := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z hz
  obtain ⟨_, b3, b7⟩ := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs
    (knockIn cellIn z) h1
  constructor
  · rw [a3, a7]
    rfl
  · rw [b3, b7, a3, a7]
    rfl

/-- **5. A map on ways that keeps the heading and, done twice, is the reverse, is on each heading the knock or
the knock the other way round.** -/
theorem a_map_on_ways_that_keeps_the_heading_and_done_twice_is_the_reverse_is_the_knock_or_the_knock_the_other_way_round
    (g : UWay → UWay) (hh : ∀ w, (g w).1 = w.1) (h2 : ∀ w, g (g w) = oppU w) (h : Bool) :
    (∀ a b, g (h, a, b) = knockU (h, a, b)) ∨ (∀ a b, g (h, a, b) = knockU (oppU (h, a, b))) := by
  have base : g (h, false, false) = (h, true, false) ∨ g (h, false, false) = (h, false, true) := by
    have e1 := hh (h, false, false)
    have e2 := h2 (h, false, false)
    rcases hg : g (h, false, false) with ⟨h', a, b⟩
    rw [hg] at e1 e2
    have hh' : h' = h := e1
    subst hh'
    cases a <;> cases b
    · exfalso
      rw [hg] at e2
      simp [oppU] at e2
    · right
      rfl
    · left
      rfl
    · exfalso
      have e4 : g (h', true, true) = (h', true, true) := e2
      have e3 := h2 (h', true, true)
      rw [e4, e4] at e3
      simp [oppU] at e3
  rcases base with b0 | b0
  · left
    have b1 : g (h, true, false) = (h, true, true) := by
      have e := h2 (h, false, false)
      rw [b0] at e
      exact e
    have b2 : g (h, true, true) = (h, false, true) := by
      have e := h2 (h, true, false)
      rw [b1] at e
      exact e
    have b3 : g (h, false, true) = (h, false, false) := by
      have e := h2 (h, true, true)
      rw [b2] at e
      exact e
    intro a b
    cases a <;> cases b
    · exact b0
    · exact b3
    · exact b1
    · exact b2
  · right
    have b1 : g (h, false, true) = (h, true, true) := by
      have e := h2 (h, false, false)
      rw [b0] at e
      exact e
    have b2 : g (h, true, true) = (h, true, false) := by
      have e := h2 (h, false, true)
      rw [b1] at e
      exact e
    have b3 : g (h, true, false) = (h, false, false) := by
      have e := h2 (h, true, true)
      rw [b2] at e
      exact e
    intro a b
    cases a <;> cases b
    · exact b0
    · exact b1
    · exact b3
    · exact b2

/-- **6. The ways of a context with both of its settled modulators knocked are its ways knocked.** -/
theorem the_ways_of_a_context_with_both_settled_modulators_knocked_are_its_ways_knocked
    (c : St modulator × St modulator) (h1 : APFPaper5.K1.SideAndRing.held (readsCell c.1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell c.2)) :
    waysOf (knockIn cellIn c.1, knockIn cellIn c.2) = knockT (waysOf c) := by
  obtain ⟨_, a3, a7⟩ := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs c.1 h1
  obtain ⟨_, b3, b7⟩ := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs c.2 h2
  funext v
  have k1 := congrFun (knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way
    (true, (readsCell c.1).2 3, (readsCell c.1).2 7)) v
  have k2 := congrFun (knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way
    (false, (readsCell c.2).2 3, (readsCell c.2).2 7)) v
  show single (true, (readsCell (knockIn cellIn c.1)).2 3, (readsCell (knockIn cellIn c.1)).2 7) v +
      single (false, (readsCell (knockIn cellIn c.2)).2 3, (readsCell (knockIn cellIn c.2)).2 7) v =
    knockT (single (true, (readsCell c.1).2 3, (readsCell c.1).2 7)) v +
      knockT (single (false, (readsCell c.2).2 3, (readsCell c.2).2 7)) v
  rw [a3, a7, b3, b7, k1, k2]
  rfl

/-- **7. The tally of a family with both modulators of every settled member knocked is its tally knocked.** -/
theorem the_tally_of_a_family_with_every_settled_modulator_knocked_is_its_tally_knocked (fam : Family)
    (hs : ∀ c ∈ fam, APFPaper5.K1.SideAndRing.held (readsCell c.1) ∧
      APFPaper5.K1.SideAndRing.held (readsCell c.2)) :
    tallyOf (fam.map fun c => (knockIn cellIn c.1, knockIn cellIn c.2)) = knockT (tallyOf fam) := by
  induction fam with
  | nil =>
    funext v
    simp [tallyOf, knockT]
  | cons c fam ih =>
    have e1 : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    have e2 : tallyOf ((c :: fam).map fun c => (knockIn cellIn c.1, knockIn cellIn c.2)) =
        waysOf (knockIn cellIn c.1, knockIn cellIn c.2) +
          tallyOf (fam.map fun c => (knockIn cellIn c.1, knockIn cellIn c.2)) := by
      simp [tallyOf]
    rw [e1, e2, ih (fun c' hc' => hs c' (by simp [hc'])),
      the_ways_of_a_context_with_both_settled_modulators_knocked_are_its_ways_knocked c
        (hs c (by simp)).1 (hs c (by simp)).2]
    funext v
    rfl

/-- **8. A reading of tallies as a whole number that adds is given by what it reads at single ways.** -/
theorem a_reading_of_tallies_that_adds_is_given_by_what_it_reads_at_single_ways (N : Tally → ℤ)
    (hadd : ∀ a b : Tally, N (a + b) = N a + N b) (n : Tally) :
    N n = ∑ w, n w * N (single w) := by
  have hs : ∀ w : UWay, (single w : Tally) = Pi.single w (1 : ℤ) := by
    intro w
    funext v
    simp [single, Pi.single_apply]
  have hn : n = ∑ w, n w • (Pi.single w (1 : ℤ) : Tally) := by
    funext v
    simp [Finset.sum_apply, Pi.single_apply]
  have key : (AddMonoidHom.mk' N hadd) n = ∑ w, n w • (AddMonoidHom.mk' N hadd) (Pi.single w (1 : ℤ)) := by
    conv_lhs => rw [hn]
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_zsmul]
  have key' : N n = ∑ w, n w • N (Pi.single w (1 : ℤ)) := key
  rw [key']
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hs w, smul_eq_mul]

/-- **9. So the number of a tally is the only reading of tallies that adds, part by part, and reads the tally
of one way as that way's number.** -/
theorem so_the_number_of_a_tally_is_the_only_reading_that_adds_and_reads_one_way_as_its_number
    (N : Tally → Num4)
    (hadd : ∀ a b : Tally, (N (a + b)).r = (N a).r + (N b).r ∧ (N (a + b)).x = (N a).x + (N b).x ∧
      (N (a + b)).y = (N a).y + (N b).y ∧ (N (a + b)).z = (N a).z + (N b).z)
    (h1 : ∀ w, N (single w) = numU w) (n : Tally) : N n = numT n := by
  ext
  · have e := a_reading_of_tallies_that_adds_is_given_by_what_it_reads_at_single_ways (fun t => (N t).r)
      (fun a b => (hadd a b).1) n
    simp only [h1] at e
    exact e
  · have e := a_reading_of_tallies_that_adds_is_given_by_what_it_reads_at_single_ways (fun t => (N t).x)
      (fun a b => (hadd a b).2.1) n
    simp only [h1] at e
    exact e
  · have e := a_reading_of_tallies_that_adds_is_given_by_what_it_reads_at_single_ways (fun t => (N t).y)
      (fun a b => (hadd a b).2.2.1) n
    simp only [h1] at e
    exact e
  · have e := a_reading_of_tallies_that_adds_is_given_by_what_it_reads_at_single_ways (fun t => (N t).z)
      (fun a b => (hadd a b).2.2.2) n
    simp only [h1] at e
    exact e

end APFSib.TheTallyChoices

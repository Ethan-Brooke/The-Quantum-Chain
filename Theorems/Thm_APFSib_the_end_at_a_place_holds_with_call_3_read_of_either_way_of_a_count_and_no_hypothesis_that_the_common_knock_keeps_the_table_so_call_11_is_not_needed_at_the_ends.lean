/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFSib_the_end_at_a_place_holds_with_call_3_read_of_either_way_of_a_count_and_no_hypothesis_that_the_common_knock_keeps_the_table_so_call_11_is_not_needed_at_the_ends
title: The end at a place on the ring holds with the reversal on both ways of a count and no hypothesis that the common knock keeps the table; so K3's end at a place holds with call 3 read of either way of a count, and call 11 is not needed at the ends
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's MSG 266 (2026-12-08 17:35 Pacific) and her check file
 WayRoundCheck/TheEndAtAPlaceWithoutTheKnock.lean (sha256 3682217d846f35a8be49a70a4557b140bf0320f37ce258ac882c6c3e3084ab3f),
 carried here in tree form with her proofs unchanged; the author to Sib, 17:28 Pacific: "What more can you do to
 start the whittling process?"; the author to this seat, 17:43 Pacific: "Proceed". Statement 7 of the ring end
 (its hypothesis hk, the common knock keeps the table: call 11 with the knock a hold), and row 460 (K3's end at a
 place, with the sign as call 3 reads it under call 2's setting). Call 3: "a held way with its sign turned counts
 as minus that way"; its derivation in pass 369: against everything it meets.
status: PROVED as stated, about the tally of a family on the ring. Nothing is derived from the inputs.
statement: in words.
 1. The end at a place on the ring: if every record of an object reads a family through its counts one and two
    ways at a time, by a table that the reverse of either way turns over, then two families of one number are one
    object, by B01 read as the end reads it. No hypothesis that the common knock keeps the table.
 2. K3's end at a place, with call 3 in its typed form for the first way of a count and the same form for the
    second, and no hypothesis that the common knock keeps the table.
note: Statement 7 of the ring end used its hypothesis that the common knock keeps the table only to get that the
 reverse of the second way turns the table over. Statement 1 takes that directly. Statement 2 supplies it from call
 3 read of the second way of a count, as statement 7 supplied the first from call 3 read of the first. Proofs are
 Sib's, unchanged; names of her namespace changed to the tree's. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFPaper5_K3_the_end_at_a_place_with_the_sign_as_call_3_reads_it_under_call_2s_setting_record_104_on_the_tally_is_a_theorem_of_that_setting_and_not_needed_beside_calls_2_and_3

set_option autoImplicit false

namespace APFSib.EndAtAPlaceEitherWay

open APFOne.FamilyOnTheRing
open APFSib.UnitWays
open APFOne.TheFamilyOnTheRing

/-- The end at a place on the ring, with the reversal on both ways and no hypothesis that the common knock
keeps the table. -/
theorem the_end_at_a_place_on_the_ring_with_the_reversal_on_both_ways_and_no_knock {O ι : Type*}
    (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (oppU w) w' = -P w w') ∧ (∀ w w', P w (oppU w') = -P w w') ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' := by
  apply hB01
  intro k
  obtain ⟨P, m, g, hr, hr2, hg⟩ := hcounts k
  have first : ∀ t : Tally, ∑ w, ∑ w', tallyOf fam w * P w w' * t w' =
      ∑ w, ∑ w', tallyOf fam' w * P w w' * t w' := fun t =>
    APFPaper5.K3.CountsReadOnlyTheNumber.a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number
      P hr _ _ t h
  have second : ∀ t : Tally, ∑ w, ∑ w', t w * P w w' * tallyOf fam w' =
      ∑ w, ∑ w', t w * P w w' * tallyOf fam' w' := by
    intro t
    have e := APFPaper5.K3.CountsReadOnlyTheNumber.a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number
      (fun w w' => P w' w) (fun w w' => hr2 w' w) (tallyOf fam) (tallyOf fam') t h
    have sw : ∀ u : Tally, ∑ w, ∑ w', t w * P w w' * u w' = ∑ w, ∑ w', u w * P w' w * t w' := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      ring
    rw [sw (tallyOf fam), sw (tallyOf fam')]
    exact e
  rw [hg, hg, (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam).1,
    (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam).2,
    (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam').1,
    (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam').2,
    first m, first (tallyOf fam), second (tallyOf fam')]

/-- K3's end at a place, with call 3 read of either way of a count ("a held way with its sign turned counts as
minus that way", wherever it is counted) and no hypothesis that the common knock keeps the table. -/
theorem k3s_end_at_a_place_with_call_3_of_either_way_and_no_knock {O ι : Type*}
    (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w u v : UWay, (u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) → u ≠ w →
        P u v = -P w v) ∧
      (∀ w u v : UWay, (u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) → u ≠ w →
        P v u = -P v w) ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' := by
  refine the_end_at_a_place_on_the_ring_with_the_reversal_on_both_ways_and_no_knock obj ρ hB01
    (fun k => ?_) fam fam' h
  obtain ⟨P, m, g, h3, h3', hg⟩ := hcounts k
  refine ⟨P, m, g,
    (APFPaper5.K3.SignAsCall3Reads.call_3_under_call_2s_setting_is_the_reverse_turning_every_reading_over P).1 h3,
    ?_, hg⟩
  have e := (APFPaper5.K3.SignAsCall3Reads.call_3_under_call_2s_setting_is_the_reverse_turning_every_reading_over
    (fun a b => P b a)).1 (fun w u v hl hne => h3' w u v hl hne)
  exact fun w w' => e w' w

end APFSib.EndAtAPlaceEitherWay

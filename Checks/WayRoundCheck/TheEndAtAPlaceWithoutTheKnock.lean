/-
A check file, beside the tree (Sib, 8 December 2026). Imports the ring end only.

The end at a place on the ring (statement 7 of the ring end) assumes of each record's table P that the common
knock keeps it (hk) and that reversing the first way turns it over (hr). Its proof uses hk only to get that
reversing the second way turns it over. Here the end is proved with the reversal on both ways (as call 3 reads:
a held way with its sign turned counts as minus that way, wherever it is counted) and no hk.
-/
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

import Theorems.Thm_APFPaper5_K3_the_end_at_a_place_with_the_sign_as_call_3_reads_it_under_call_2s_setting_record_104_on_the_tally_is_a_theorem_of_that_setting_and_not_needed_beside_calls_2_and_3

set_option autoImplicit false

namespace SibWayRound.EndAtAPlace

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

end SibWayRound.EndAtAPlace

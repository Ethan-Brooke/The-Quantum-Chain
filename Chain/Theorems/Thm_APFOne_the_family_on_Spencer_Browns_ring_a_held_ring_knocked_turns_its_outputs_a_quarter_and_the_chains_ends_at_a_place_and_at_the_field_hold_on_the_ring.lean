/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
title: The family on Spencer-Brown's ring: a held ring knocked turns its outputs a quarter, and the chain's ends at
 a place and at the field hold on the ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 12:08 Pacific: "The first coordinate and proceed"
 (record 117): rebuild the family on Spencer-Brown's ring directly. Split with Sib by this seat's MSG 088: this
 seat types the definitions (row 414) and the chain's ends on them. Rulings named, by the records on file: B01
 as call 7 reads it; call 6 (record 111), a family's records are its counts one and two ways at a time; record
 104 with calls 2 and 3, the reverse turns every reading over; call 11 with the knock a hold, the knock keeps
 the tables; record 116 (call 21), the end at a place; call 19 (record 115), held is settled; call 8, read of a
 family, the grid's number at a point is the family's number. Imported: row 414; row 353 (a settled ring is
 one of four); the knock lemmas of the K3 file on file; Sib's row 412, statement 4; and, for statements 9 and
 10 only, row 374 and the wire file of 26 November.
status: PROVED, of the definitions of row 414 and K1's ring, from the named hypotheses of each statement.
statement: in words.
 1. A held ring knocked is held, and its two outputs turn a quarter: mark 3 becomes mark 7 turned over, and
    mark 7 becomes mark 3.
 2. So the ways of a context of two held rings, both knocked, are its ways knocked.
 3. So the tally of a family of held rings, all knocked, is its tally knocked.
 4. Counts one and two ways at a time read a family on the ring only through its tally.
 5. Row 375's first end, on the ring: where a family's records are its counts, by B01 two families of one
    tally are one.
 6. Row 375's second end, on the ring: a family's tally has as its number the sum of its members' numbers.
 7. The end at a place (record 116), on the ring: where every record of a family is a count one and two ways at
    a time by a table the knock keeps and the reverse turns over, two families of one number are one object.
 8. The field's end, on the ring: with every ring held, a field of the grid's numbers in step with a field of
    families stays in step when the grid turns and every ring at every point is knocked.
 9. Off the chain: the old family's tally is the tally of its modulators read on the ring.
 10. Off the chain: the old knock of both modulators reads as the ring's knock.
note: What it shows. The chain's ends at a place and at the field hold with the family defined on K1's ring,
 that is, on Spencer-Brown's eightStep with a side, and not on the world of marks with wires. Statements 9 and
 10 tie the old family to the new: what the old family's modulators read is a family on the ring, with the same
 tally, and the old knock is the ring's knock. They are off the chain. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFOne_AFamilyOnSpencerBrownsRingContextsOfTwoRingsTheWaysEachHoldsTheTallyTheyHoldTheirCountsAndAFieldOfThem
import Definitions.Def_APFOne_AFamilyOfContextsOfTwoModulatorsAtAPointTheWaysEachHoldsTheTallyTheyHoldAndTheirCountsOneAndTwoWaysAtATime
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses
import Theorems.Thm_APFPaper5_K3_a_count_on_pairs_of_ways_that_the_common_knock_keeps_and_where_the_reverse_carries_minus_the_number_reads_a_tally_only_through_its_number_so_A2_realizes_it_by_its_number
import Theorems.Thm_APFSib_a_field_of_families_the_field_of_marks_is_its_case_of_one_member_at_each_point_row_372s_end_holds_for_it_and_which_fields_of_numbers_are_in_step_with_one

set_option autoImplicit false

namespace APFOne.TheFamilyOnTheRing

open APFOne.FamilyOnTheRing
open APFSib.UnitWays
open APFPaper5.K1.SideAndRing (held knock)
open LawsOfForm

/-- **1. A held ring knocked is held, and its two outputs turn a quarter.** -/
theorem a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter (z : APFPaper5.K1.SideAndRing.St) (hz : held z) :
    held (knock z) ∧ (knock z).2 3 = !(z.2 7) ∧ (knock z).2 7 = z.2 3 := by
  obtain ⟨a, s⟩ := z
  have hs : eightStep a s = s := hz
  rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    refine ⟨?_, rfl, rfl⟩ <;> show eightStep _ _ = _ <;> funext i <;> fin_cases i <;> rfl

/-- **2. The ways of a context of two held rings, both knocked, are its ways knocked.** -/
theorem the_ways_of_a_context_of_two_held_rings_knocked_are_its_ways_knocked (c : Ctx2) (h1 : held c.1) (h2 : held c.2) :
    waysOf (knock c.1, knock c.2) = knockT (waysOf c) := by
  obtain ⟨_, e13, e17⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter c.1 h1
  obtain ⟨_, e23, e27⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter c.2 h2
  funext v
  simp only [waysOf, knockT, e13, e17, e23, e27, single]
  obtain ⟨b, x, y⟩ := v
  generalize c.1.2 3 = p1; generalize c.1.2 7 = q1; generalize c.2.2 3 = p2; generalize c.2.2 7 = q2
  cases b <;> cases x <;> cases y <;> cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> rfl

/-- **3. The tally of a family of held rings, all knocked, is its tally knocked.** -/
theorem the_tally_of_a_family_of_held_rings_all_knocked_is_its_tally_knocked (fam : Family) (hs : ∀ c ∈ fam, held c.1 ∧ held c.2) :
    tallyOf (fam.map fun c => (knock c.1, knock c.2)) = knockT (tallyOf fam) := by
  induction fam with
  | nil => funext v; simp [tallyOf, knockT]
  | cons c fam ih =>
    have hc := hs c (List.mem_cons_self ..)
    have hrest : ∀ d ∈ fam, held d.1 ∧ held d.2 := fun d hd => hs d (List.mem_cons_of_mem _ hd)
    have e1 : tallyOf ((c :: fam).map fun c => (knock c.1, knock c.2)) =
        waysOf (knock c.1, knock c.2) + tallyOf (fam.map fun c => (knock c.1, knock c.2)) := by
      simp [tallyOf]
    have e2 : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    rw [e1, e2, ih hrest, the_ways_of_a_context_of_two_held_rings_knocked_are_its_ways_knocked c hc.1 hc.2]
    funext v; simp [knockT]

/-- **4. Counts one and two ways at a time read a family on the ring only through its tally.** -/
theorem counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally (P : UWay → UWay → ℤ) (m : Tally) (fam : Family) :
    countOne P m fam = ∑ v, ∑ v', tallyOf fam v * P v v' * m v' ∧
      countTwo P fam = ∑ v, ∑ v', tallyOf fam v * P v v' * tallyOf fam v' := by
  have lin1 : ∀ (L : Family) (n : Tally),
      (L.map fun c => ∑ v, ∑ v', waysOf c v * P v v' * n v').sum =
        ∑ v, ∑ v', tallyOf L v * P v v' * n v' := by
    intro L n
    induction L with
    | nil => simp [tallyOf]
    | cons c L ih =>
      have e : tallyOf (c :: L) = waysOf c + tallyOf L := by simp [tallyOf]
      rw [List.map_cons, List.sum_cons, ih, e]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have lin2 : ∀ (L : Family) (n : Tally),
      (L.map fun c' => ∑ v, ∑ v', n v * P v v' * waysOf c' v').sum =
        ∑ v, ∑ v', n v * P v v' * tallyOf L v' := by
    intro L n
    induction L with
    | nil => simp [tallyOf]
    | cons c L ih =>
      have e : tallyOf (c :: L) = waysOf c + tallyOf L := by simp [tallyOf]
      rw [List.map_cons, List.sum_cons, ih, e]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  refine ⟨lin1 fam m, ?_⟩
  unfold countTwo
  rw [← lin1 fam (tallyOf fam)]
  congr 1
  apply List.map_congr_left
  intro c _
  exact lin2 fam (waysOf c)

/-- **5. The end of row 375, on the ring: where a family's records are its counts, by B01 two families of one
tally are one.** -/
theorem so_where_a_familys_records_are_its_counts_by_B01_two_families_on_the_ring_of_one_tally_are_one {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : tallyOf fam = tallyOf fam') : obj fam = obj fam' := by
  apply hB01
  intro k
  obtain ⟨P, m, g, hg⟩ := hcounts k
  rw [hg, hg, (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam).1, (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam).2,
    (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam').1, (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam').2, h]

/-- **6. The end of row 375, on the ring: a family's tally has as its number the sum of its members' numbers.** -/
theorem a_familys_tally_on_the_ring_has_as_its_number_the_sum_of_its_members_numbers (fam : Family) :
    (numT (tallyOf fam)).r = (fam.map fun c => (numT (waysOf c)).r).sum ∧
      (numT (tallyOf fam)).x = (fam.map fun c => (numT (waysOf c)).x).sum ∧
      (numT (tallyOf fam)).y = (fam.map fun c => (numT (waysOf c)).y).sum ∧
      (numT (tallyOf fam)).z = (fam.map fun c => (numT (waysOf c)).z).sum := by
  have hadd : ∀ n m : Tally, (numT (n + m)).r = (numT n).r + (numT m).r ∧
      (numT (n + m)).x = (numT n).x + (numT m).x ∧ (numT (n + m)).y = (numT n).y + (numT m).y ∧
      (numT (n + m)).z = (numT n).z + (numT m).z := by
    intro n m
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [numT, add_mul, Finset.sum_add_distrib]
  induction fam with
  | nil => simp [tallyOf, numT]
  | cons c fam ih =>
    have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    obtain ⟨h1, h2, h3, h4⟩ := hadd (waysOf c) (tallyOf fam)
    obtain ⟨i1, i2, i3, i4⟩ := ih
    simp only [List.map_cons, List.sum_cons, e]
    exact ⟨h1.trans (by rw [i1]), h2.trans (by rw [i2]), h3.trans (by rw [i3]), h4.trans (by rw [i4])⟩

/-- **7. The end at a place (record 116), on the ring: where every record of a family is a count one and two
ways at a time by a table the knock keeps and the reverse turns over, two families of one number are one
object, by B01.** -/
theorem the_end_at_a_place_on_the_ring_two_families_of_one_number_are_one_object_by_B01 {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' := by
  apply hB01
  intro k
  obtain ⟨P, m, g, hk, hr, hg⟩ := hcounts k
  have hr2 : ∀ w w', P w (oppU w') = -P w w' := by
    intro w w'
    have e1 := hk (knockU (knockU (knockU w))) (knockU w')
    have e2 := hk (knockU (knockU w)) w'
    rw [APFPaper5.K3.CountsReadOnlyTheNumber.the_knock_done_four_times_is_doing_nothing] at e1
    rw [← APFPaper5.K3.CountsReadOnlyTheNumber.the_knock_done_twice_is_the_reverse w', e1, e2,
      APFPaper5.K3.CountsReadOnlyTheNumber.the_knock_done_twice_is_the_reverse, hr]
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
  rw [hg, hg, (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam).1, (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam).2,
    (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam').1, (counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam').2,
    first m, first (tallyOf fam), second (tallyOf fam')]

/-- **8. The field's end, on the ring: with every ring held, a field of the grid's numbers in step with a field
of families stays in step when the grid turns and every ring at every point is knocked.** -/
theorem the_fields_end_on_the_ring_a_field_in_step_with_a_field_of_families_stays_in_step_when_the_grid_turns_and_every_ring_is_knocked (F : APFPaper6.TurnRule3.V3 → APFPaper6.TurnRule3.Num4) (FF : FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) (hF : ∀ p, F p = numT (tallyOf (FF p))) :
    ∀ p, APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (F p) =
      numT (tallyOf ((FF p).map fun c => (knock c.1, knock c.2))) := by
  intro p
  rw [the_tally_of_a_family_of_held_rings_all_knocked_is_its_tally_knocked (FF p) (hs p),
    APFSib.AFieldOfFamilies.the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number, hF p]

/-- **9. Off the chain: the old family's tally is the tally of its modulators read on the ring.** -/
theorem off_the_chain_the_old_familys_tally_is_the_tally_of_its_modulators_read_on_the_ring (fam : APFOne.FamilyAtAPoint.Family) :
    APFOne.FamilyAtAPoint.tallyOf fam =
      tallyOf (fam.map fun c => (APFMark.Inside.readsCell c.1, APFMark.Inside.readsCell c.2)) := by
  simp only [APFOne.FamilyAtAPoint.tallyOf, tallyOf, List.map_map]
  rfl

/-- **10. Off the chain: the old knock of both modulators reads as the ring's knock.** -/
theorem off_the_chain_the_old_knock_of_both_modulators_reads_as_the_rings_knock (c : APFMark.Inside.St APFMark.Inside.modulator × APFMark.Inside.St APFMark.Inside.modulator) :
    (APFMark.Inside.readsCell (APFMark.Inside.knockIn APFMark.Inside.cellIn c.1),
        APFMark.Inside.readsCell (APFMark.Inside.knockIn APFMark.Inside.cellIn c.2)) =
      (knock (APFMark.Inside.readsCell c.1), knock (APFMark.Inside.readsCell c.2)) := by
  rw [APFMark.Inside.a_knock_given_the_cell_reads_as_the_archives_knock,
    APFMark.Inside.a_knock_given_the_cell_reads_as_the_archives_knock]

end APFOne.TheFamilyOnTheRing

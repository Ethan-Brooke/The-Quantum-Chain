/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFClosedWorld_record_class_with_member_kept_records_call_7_is_closure_member_by_member_but_two_families_of_one_number_are_then_not_one_so_the_families_end_needs_the_counts
title: The record class for families. With member-kept records, call 7 is closure member by member: what no
 such record tells apart holds one tally, and indeed the same members' pairs. But then two families of one
 number are not one, so the families end needs its records to be counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 131 (the author, 2026-12-07 09:08: "Record class"). BASIS 25 (call 7 stays
 while calls 6 and 12 stand). Calls 6 and 12 (records 110 and 111): a family's records are counts. Call 7
 (record 109): what no record tells apart is one. Call 21 (record 116): the chain's end at a place is row 405,
 statement 10, "where a family's records are counts …, by B01 two families of one number are one". ON FILE AND
 USED AS LEMMAS: row 405 (Sib's lead L15), statements 9 and 10; row 467 (recordProfile_eq_iff,
 restOrKnockPlace_occupantSteps, restOrKnockPlace_canRest). The Seeker's onWire (2026-12-07), which this file
 does not import: it is one member-kept stretch record, and statements 6 to 8 here are the general form of what
 it shows.
status: PROVED, of SUPPLIED data (the definitions file of this row; row 467's place of pairs; row 405's
 families at a point). Way (a) and the
 rest hold at row 466's place by row 467. Nothing is derived from the six inputs.
statement: in words.
 1. A family's tally is read off its members' held pairs.
 2. Its member-kept records and its members' held pairs determine each other (row 467, member by member).
 3. **Call 7 under member-kept records, as a theorem**: two families no member-kept record tells apart hold the
    same members' pairs, and so one tally.
 4. The same with the members unordered: if the member-kept records agree as a collection (up to the order of
    the members), the tallies agree, and so do the members' pairs as a collection.
 5. Member-kept records see more than the tally: two families with one tally, paired differently, have
    different member-kept records even as collections.
 6. **Member-kept records are not counts**: two families of one number (row 405, statement 9) have different
    member-kept records, even as collections. No function of the number gives them.
 7. **So with member-kept records the families end fails**: read with the object as what such records read, two
    families of one number are not one.
 8. Put together: with records that are counts (calls 6 and 12), the end holds and call 7 is B01 read for
    records (row 468); with member-kept records, call 7 is a theorem but the end's conclusion is false.
note: What it shows for the record-class question. Widening a family's records from counts to member-kept records
 does not take call 7 off the list while keeping the end: it trades the end. Under member-kept records the object
 a family's records read is its members' held pairs (as a collection), finer than its tally and finer than its
 number; the end's "two of one number are one" then fails at row 405's own pair. So call 7 can leave by this
 route only if the families end is restated. Not shown: the cost of keeping member identity (a retained link,
 record 114, the 28 November joint-link ruling, B06), which this result makes moot unless the end is restated;
 the bridge from the physical modulator to the place of pairs (for rings, the Seeker's tracks and normal, not in the
 tree); many places. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_RecordClassAFamilysMemberKeptRecordsEachMembersTwoModulatorsReadAtTheirHeldPairsAsRow467sRecordProfilesKeptMemberByMember
import Theorems.Thm_APFClosedWorld_under_calls_44_and_45_as_named_hypotheses_if_each_occupant_step_rests_or_reenters_its_marks_closure_holds_at_a_place_the_second_clause_follows_and_rest_is_needed
import Theorems.Thm_APFSib_lead_L15_no_tally_below_nought_is_needed_under_the_ends_a_familys_tally_has_equal_headings_A2_among_families_leaves_two_of_one_number_and_B01_with_the_counts_makes_them_one

set_option autoImplicit false

namespace APFClosedWorld.RecordClass

open APFOne.FamilyAtAPoint APFSib.TallyThm APFSib.UnitWays APFSib.TalliesBelowNought
open APFMark.Inside (St modulator readsCell)
open APFClosedWorld.Occupant

/-! ## 1 and 2. The tally from the members' pairs; the member-kept records and the members' pairs -/

theorem tallyOf_eq_sum_over_memberPairs (fam : Family) :
    tallyOf fam = ((memberPairs fam).map waysOfPair).sum := by
  simp only [tallyOf, memberPairs, List.map_map]
  rfl

/-- At row 466's place, a pair's record profile is its pair's alone (row 467, with way (a) and a rest). -/
theorem recordProfile_injective :
    Function.Injective (fun p : Bool × Bool => restOrKnockPlace.recordProfile p) := fun p p' h =>
  (recordProfile_eq_iff restOrKnockPlace restOrKnockPlace_occupantSteps restOrKnockPlace_canRest p p').1 h

theorem decodeProfile_recordProfile (p : Bool × Bool) :
    decodeProfile (restOrKnockPlace.recordProfile p) = p := by
  have h : ∃ q : Bool × Bool, restOrKnockPlace.recordProfile q = restOrKnockPlace.recordProfile p := ⟨p, rfl⟩
  unfold decodeProfile
  simp only [dif_pos h]
  exact recordProfile_injective (Classical.choose_spec h)

theorem memberRecords_decode (fam : Family) :
    (memberRecords fam).map decodePair = memberPairs fam := by
  simp only [memberRecords, memberPairs, List.map_map, Function.comp_def, decodePair,
    decodeProfile_recordProfile]

/-- **2.** The member-kept records and the members' pairs determine each other. -/
theorem memberRecords_eq_iff (fam fam' : Family) :
    memberRecords fam = memberRecords fam' ↔ memberPairs fam = memberPairs fam' := by
  constructor
  · intro h
    rw [← memberRecords_decode fam, ← memberRecords_decode fam', h]
  · intro h
    have e : ∀ g : Family, memberRecords g = (memberPairs g).map
        (fun q => (restOrKnockPlace.recordProfile q.1, restOrKnockPlace.recordProfile q.2)) := by
      intro g
      simp only [memberRecords, memberPairs, List.map_map, Function.comp_def]
    rw [e, e, h]

/-! ## 3 and 4. Call 7 under member-kept records, as a theorem -/

/-- **3. Call 7 under member-kept records**: what no member-kept record tells apart holds the same members'
pairs, and so one tally. -/
theorem under_member_kept_records_what_no_record_tells_apart_holds_one_tally (fam fam' : Family)
    (h : memberRecords fam = memberRecords fam') :
    memberPairs fam = memberPairs fam' ∧ tallyOf fam = tallyOf fam' := by
  have hp := (memberRecords_eq_iff fam fam').1 h
  exact ⟨hp, by rw [tallyOf_eq_sum_over_memberPairs, tallyOf_eq_sum_over_memberPairs, hp]⟩

/-- **4.** The same with the members unordered. -/
theorem under_member_kept_records_as_a_collection_the_tallies_agree (fam fam' : Family)
    (h : (memberRecords fam).Perm (memberRecords fam')) :
    (memberPairs fam).Perm (memberPairs fam') ∧ tallyOf fam = tallyOf fam' := by
  have hp : (memberPairs fam).Perm (memberPairs fam') := by
    rw [← memberRecords_decode fam, ← memberRecords_decode fam']
    exact h.map decodePair
  refine ⟨hp, ?_⟩
  rw [tallyOf_eq_sum_over_memberPairs, tallyOf_eq_sum_over_memberPairs]
  exact (hp.map waysOfPair).sum_eq

/-! ## 5. Member-kept records see more than the tally -/

/-- **5.** Two families with one tally, paired differently, have different member-kept records, even as
collections: (00, 00) with (10, 10), against (00, 10) with (10, 00). -/
theorem member_kept_records_see_the_pairing_which_the_tally_does_not :
    ∃ fam fam' : Family, tallyOf fam = tallyOf fam' ∧
      ¬ (memberRecords fam).Perm (memberRecords fam') := by
  obtain ⟨s, hs⟩ := APFSib.QsAddedWordsOnAFamily.every_two_outputs_are_read_from_some_state_of_the_modulator
  have hp : ∀ a b : Bool, modPair (s a b) = (a, b) := fun a b => by
    simp only [modPair, (hs a b).1, (hs a b).2]
  let fam : Family := [(s false false, s false false), (s true false, s true false)]
  let fam' : Family := [(s false false, s true false), (s true false, s false false)]
  have e1 : memberPairs fam = [((false, false), (false, false)), ((true, false), (true, false))] := by
    simp only [fam, memberPairs, List.map_cons, List.map_nil, hp]
  have e2 : memberPairs fam' = [((false, false), (true, false)), ((true, false), (false, false))] := by
    simp only [fam', memberPairs, List.map_cons, List.map_nil, hp]
  refine ⟨fam, fam', ?_, fun h => ?_⟩
  · rw [tallyOf_eq_sum_over_memberPairs, tallyOf_eq_sum_over_memberPairs, e1, e2]
    funext v
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply, waysOfPair,
      Pi.zero_apply]
    ring
  · have hq := (under_member_kept_records_as_a_collection_the_tallies_agree _ _ h).1
    rw [e1, e2] at hq
    exact absurd hq (by decide)

/-! ## 6 and 7. Member-kept records are not counts; with them the families end fails -/

/-- **6.** Two families of one number (row 405, statement 9) have different member-kept records, even as
collections. -/
theorem two_families_of_one_number_have_different_member_kept_records :
    ∃ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') ∧
      ¬ (memberRecords fam).Perm (memberRecords fam') ∧ memberRecords fam ≠ memberRecords fam' := by
  obtain ⟨fam, fam', hnum, hne, -⟩ :=
    among_families_two_of_least_count_for_their_job_have_one_number_and_different_tallies
  have hperm : ¬ (memberRecords fam).Perm (memberRecords fam') := fun h =>
    hne (under_member_kept_records_as_a_collection_the_tallies_agree fam fam' h).2
  exact ⟨fam, fam', hnum, hperm, fun h => hperm (h ▸ List.Perm.refl _)⟩

/-- **6, said of the number.** No function of the number gives the member-kept records, even as collections. -/
theorem member_kept_records_are_not_a_function_of_the_number :
    ¬ ∃ g : APFPaper6.TurnRule3.Num4 → List (RecordProfile × RecordProfile),
      ∀ fam : Family, (memberRecords fam).Perm (g (numT (tallyOf fam))) := by
  rintro ⟨g, hg⟩
  obtain ⟨fam, fam', hnum, hperm, -⟩ := two_families_of_one_number_have_different_member_kept_records
  apply hperm
  have h1 := hg fam
  have h2 := hg fam'
  rw [hnum] at h1
  exact h1.trans h2.symm

/-- **7. With member-kept records the families end fails**: read with the object as what such records read,
two families of one number are not one. -/
theorem with_member_kept_records_two_families_of_one_number_are_not_one :
    ¬ ∀ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') →
      (memberRecords fam).Perm (memberRecords fam') := by
  intro hend
  obtain ⟨fam, fam', hnum, hperm, -⟩ := two_families_of_one_number_have_different_member_kept_records
  exact hperm (hend fam fam' hnum)

/-! ## 8. The record class decides which: the end, or call 7 as a theorem -/

/-- **8.** With records that are counts the end holds by B01 (row 405, statement 10); with member-kept records
call 7 is a theorem (3) and the end's conclusion is false (7). -/
theorem the_record_class_decides_between_the_end_and_call_7_as_a_theorem :
    (∀ {O ι : Type} (obj : Family → O) (ρ : ι → O → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') →
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
        ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) →
      ∀ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam') ∧
    (∀ fam fam' : Family, memberRecords fam = memberRecords fam' → tallyOf fam = tallyOf fam') ∧
    ¬ (∀ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') →
      (memberRecords fam).Perm (memberRecords fam')) :=
  ⟨fun obj ρ hB hc fam fam' h =>
      where_a_familys_records_are_counts_by_tables_the_knock_keeps_and_the_reverse_turns_over_by_B01_two_families_of_one_number_are_one
        obj ρ hB hc fam fam' h,
   fun fam fam' h => (under_member_kept_records_what_no_record_tells_apart_holds_one_tally fam fam' h).2,
   with_member_kept_records_two_families_of_one_number_are_not_one⟩

end APFClosedWorld.RecordClass

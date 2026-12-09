/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-07; not gated, not reviewed)
name: APFSib_call_7_over_the_new_worlds_at_a_place_it_is_closure_under_way_a_with_a_rest_at_the_families_end_it_is_not_the_members_closure_and_reads_the_object_as_its_records
title: Call 7 over the new worlds. At a place it is closure under way (a) with a rest; at the families end it
 is not the members' closure, and it reads the object as its records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 130 (the author to the builder, 2026-12-07 06:49: "See note from sib - we wait
 on input decision"), confirming his words to this seat, 2026-12-06 22:00: "That's a better plan, let's do
 that instead", of the plan of this seat's MSG 212. Step 2 of that plan: an end restated over the new worlds
 first, to see whether any end needs the new sentences, and in what words. The author to this seat,
 2026-12-07 07:25: "Proceed". A direction; not a ruling. Call 7 (record 109, yes): "B01, read for records: two
 objects no record tells apart are one." Call 21 (record 116, yes): the chain's end at a place is this seat's
 row 405, statement 10. ON FILE AND USED AS LEMMAS: this seat's row 405 (lead L15), statements 9 and 10; the
 builder's row 467 (pass 435), `recordProfile_eq_iff` and the control without a rest.
status: PROVED, of SUPPLIED data: the builder's general place of row 467 and the family of contexts of two
 modulators at a point (row 374). Way (a) and the rest are named hypotheses, as in row 467. Nothing is derived
 from the six inputs.
statement: in words.
 1. At a place under way (a) where some step rests, what no committed record tells apart is one held pair.
    That is call 7 at a place, with the held pair as the object.
 2. So at such a place, call 7 read with the object as the held pair and call 7 read with the object as its
    record profile say the same: the two determine each other.
 3. Without a rest it fails: at the place whose only step is the knock, two different held pairs agree on
    every committed record.
 4. The families end without call 7: where every record of a family is a count one and two ways at a time by
    a table the knock keeps and the reverse turns over, two families of one number agree on every record.
 5. Call 7 at the families end does not follow from what the members hold: for every such set of records
    there are two families no record tells apart whose tallies differ.
 6. Read with the object as its record profile, call 7's hypothesis holds by definition, and the end of row
    405 follows from statement 4.
note: What it shows, for step 2. At a place, row 467 makes call 7 a theorem under way (a) and a rest, with
 the object read as the held pair, and there the two readings of "object" agree. At the families end the two
 readings come apart: the members' held pairs (the tally) are finer than the records (the number). So call 7
 there cannot be carried up from the members' closure. It is the reading of B01 that the object is what its
 records read. The end of row 405 says no more than statement 4 does, once the object is read so. WHAT IT DOES
 NOT SHOW. That any input gives way (a) or the rest. That the object at the families end is its record
 profile: that is call 7, or a definition the author would choose. Many places, cost, the sum and space. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_lead_L15_no_tally_below_nought_is_needed_under_the_ends_a_familys_tally_has_equal_headings_A2_among_families_leaves_two_of_one_number_and_B01_with_the_counts_makes_them_one
import Theorems.Thm_APFClosedWorld_under_calls_44_and_45_as_named_hypotheses_if_each_occupant_step_rests_or_reenters_its_marks_closure_holds_at_a_place_the_second_clause_follows_and_rest_is_needed

set_option autoImplicit false

namespace APFSib.CallSevenOverTheNewWorlds

open APFClosedWorld.Occupant APFOne.FamilyAtAPoint APFSib.TallyThm APFSib.UnitWays APFSib.TalliesBelowNought

/-- **1. At a place under way (a) where some step rests, what no committed record tells apart is one held
pair.** -/
theorem at_a_place_under_way_a_with_a_rest_what_no_committed_record_tells_apart_is_one_held_pair
    {X K : Type} (P : Place X K) (hO : OccupantSteps P) (hR : P.CanRest) (x y : X)
    (h : ∀ (σ : Nat → K) (t : Nat) (i : Bool), P.recordProfile x σ t i ↔ P.recordProfile y σ t i) :
    P.out x = P.out y := by
  apply (recordProfile_eq_iff P hO hR x y).mp
  funext σ t i
  exact propext (h σ t i)

/-- **2. At such a place the held pair and the record profile determine each other.** -/
theorem at_a_place_under_way_a_with_a_rest_the_held_pair_and_the_record_profile_determine_each_other
    {X K : Type} (P : Place X K) (hO : OccupantSteps P) (hR : P.CanRest) (x y : X) :
    P.recordProfile x = P.recordProfile y ↔ P.out x = P.out y :=
  recordProfile_eq_iff P hO hR x y

/-- **3. Without a rest it fails: two different held pairs agree on every committed record.** -/
theorem without_a_rest_call_7_at_a_place_fails :
    OccupantSteps knockOnlyPlace ∧ ¬ knockOnlyPlace.CanRest ∧
    ∃ x y : Bool × Bool, knockOnlyPlace.out x ≠ knockOnlyPlace.out y ∧
      ∀ (σ : Nat → Unit) (t : Nat) (i : Bool),
        knockOnlyPlace.recordProfile x σ t i ↔ knockOnlyPlace.recordProfile y σ t i := by
  obtain ⟨h1, h2, h3, h4⟩ := control_without_a_rest_two_held_pairs_share_one_record_profile
  exact ⟨h1, h2, (true, false), (false, false), h3, fun σ t i => by rw [h4]⟩

/-- **4. The families end without call 7: two families of one number agree on every record**, where every
record is a count one and two ways at a time by a table the knock keeps and the reverse turns over. -/
theorem two_families_of_one_number_agree_on_every_record
    {ι : Type*} (r : ι → Family → Bool)
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, r k fam = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : ∀ k, r k fam = r k fam' := by
  have e := where_a_familys_records_are_counts_by_tables_the_knock_keeps_and_the_reverse_turns_over_by_B01_two_families_of_one_number_are_one
    (O := ι → Bool) (fun g k => r k g) (fun k o => o k) (fun o o' h => funext h) hcounts fam fam' h
  exact fun k => congrFun e k

/-- **5. Call 7 at the families end does not follow from what the members hold: for every set of records of
that kind, two families no record tells apart have different tallies.** -/
theorem at_the_families_end_no_such_records_tell_the_members_apart
    {ι : Type*} (r : ι → Family → Bool)
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, r k fam = g (countOne P m fam) (countTwo P fam)) :
    ∃ fam fam' : Family, (∀ k, r k fam = r k fam') ∧ tallyOf fam ≠ tallyOf fam' := by
  obtain ⟨fam, fam', hnum, hne, -⟩ :=
    among_families_two_of_least_count_for_their_job_have_one_number_and_different_tallies
  exact ⟨fam, fam', two_families_of_one_number_agree_on_every_record r hcounts fam fam' hnum, hne⟩

/-- So, read with the object as what the members hold (the tally), call 7's hypothesis is false for every
set of records of that kind. -/
theorem read_with_the_object_as_the_tally_call_7_fails_at_the_families_end
    {ι : Type*} (r : ι → Family → Bool)
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, r k fam = g (countOne P m fam) (countTwo P fam)) :
    ¬ ∀ fam fam' : Family, (∀ k, r k fam = r k fam') → tallyOf fam = tallyOf fam' := by
  intro hB
  obtain ⟨fam, fam', hr, hne⟩ := at_the_families_end_no_such_records_tell_the_members_apart r hcounts
  exact hne (hB fam fam' hr)

/-- **6. Read with the object as its record profile, call 7's hypothesis holds by definition**, and row 405's
end follows from statement 4. -/
theorem read_with_the_object_as_its_record_profile_call_7_holds_by_definition
    {ι : Type*} (r : ι → Family → Bool)
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, r k fam = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) :
    (∀ o o' : ι → Bool, (∀ k, o k = o' k) → o = o') ∧
      (fun k => r k fam) = (fun k => r k fam') :=
  ⟨fun _ _ h => funext h, funext (two_families_of_one_number_agree_on_every_record r hcounts fam fam' h)⟩

end APFSib.CallSevenOverTheNewWorlds

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFClosedWorld_the_families_end_restated_with_B01_as_written_the_held_object_is_its_members_pairs_call_7_is_a_theorem_and_the_number_no_longer_fixes_the_object
title: A candidate for the families end, restated with B01 as written: the held object is its members' pairs, as
 a collection; call 7 is a theorem; and neither the number nor the tally fixes the object
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. B01 as worded in FOUNDATION_INPUTS ("A physical object is its admissible continuation
 profile. Physical facts are fixed by that structure."). Call 7 (record 109). Call 21 (record 116): the chain's
 end at a place is "the held object is its number" (row 405, statement 10). The author, 2026-12-07 09:47 and
 09:56 (see the definitions file). ON FILE AND USED AS LEMMAS: rows 469 (the record class), 405 (statement 9) and
 468 (statement 4).
status: PROVED, of SUPPLIED data (this row's definitions; row 469's). A CANDIDATE end, beside the chain. The
 chain's end stays row 405, statement 10, until the author rules otherwise.
statement: in words. Let obj be any reading of "the object" that keeps B01 as written: two families are one
 object exactly when they have one admissible continuation profile (SameContinuation).
 1. A family's continuation readings at the start are its members' pairs; two families have one continuation
    profile exactly when they hold the same members' pairs, as a collection.
 2. **The candidate end**: under B01 as written, the held object at a place is its members' held pairs, as a
    collection. No ruling beyond B01 is used.
 3. **Call 7 is then a theorem**: what no member-kept record tells apart (row 469, as a collection) is one
    object. With a rest at row 466's place, the records read the continuation profile.
 4. **The number does not fix the object**: two families of one number (row 405, statement 9) are two objects.
    So "the held object is its number" is false under B01 as written.
 5. **Nor does the tally**: two families of one tally, paired differently, are two objects.
 6. **What the number keeps**: two families of one number agree on every count that calls 6 and 12 allow
    (row 468, statement 4). The counts read the number, not the object.
note: What this candidate trades. Restating the families end as statement 2 takes call 7 off that end (it is a
 theorem there, statement 3, and the end does not need it), and with it the end's need for calls 6 and 12. It
 gives up "the held object is its number": the end then says the object is finer than its number and its tally.
 Call 21 chose the number end; record 116 took A2, record 106 and B04 off the chain on that choice, and which
 tally is kept stayed A2's. Whether the count of rulings falls depends on whether calls 6, 7 and 12 bear on any
 other end; that is for BASIS to settle if the author adopts this. Not shown: the bridge from a raw modulator to
 its held pair (way (a), record 122 part 2); many places. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFClosedWorld_ContinuationEndAFamilysContinuationReadingsMemberByMemberAlongACommonFutureAndB01ReadAsWrittenTwoFamiliesWithOneContinuationProfile
import Theorems.Thm_APFClosedWorld_record_class_with_member_kept_records_call_7_is_closure_member_by_member_but_two_families_of_one_number_are_then_not_one_so_the_families_end_needs_the_counts
import Theorems.Thm_APFSib_call_7_over_the_new_worlds_at_a_place_it_is_closure_under_way_a_with_a_rest_at_the_families_end_it_is_not_the_members_closure_and_reads_the_object_as_its_records

set_option autoImplicit false

namespace APFClosedWorld.ContinuationEnd

open APFOne.FamilyAtAPoint APFSib.TallyThm APFSib.UnitWays APFSib.TalliesBelowNought
open APFClosedWorld.RecordClass

/-! ## 1. The continuation profile and the members' pairs -/

theorem famReading_zero (fam : Family) (σ : Nat → Bool) : famReading fam σ 0 = memberPairs fam := by
  simp only [famReading, APFClosedWorld.RestOrKnock.traj]
  exact List.map_id' _ ▸ by simp

/-- **1.** Two families have one continuation profile exactly when they hold the same members' pairs, as a
collection. -/
theorem sameContinuation_iff (fam fam' : Family) :
    SameContinuation fam fam' ↔ (memberPairs fam).Perm (memberPairs fam') := by
  constructor
  · intro h
    have h0 := h (fun _ => false) 0
    rwa [famReading_zero, famReading_zero] at h0
  · intro h σ t
    exact h.map _

/-- Families holding the same members' pairs as a collection hold one tally. -/
theorem tallyOf_eq_of_perm (fam fam' : Family) (h : (memberPairs fam).Perm (memberPairs fam')) :
    tallyOf fam = tallyOf fam' := by
  rw [tallyOf_eq_sum_over_memberPairs, tallyOf_eq_sum_over_memberPairs]
  exact (h.map waysOfPair).sum_eq

/-! ## 2. The candidate end -/

/-- **2. The candidate end**: for any reading of the object that keeps B01 as written, the held object at a
place is its members' held pairs, as a collection. -/
theorem under_B01_as_written_the_held_object_is_its_members_pairs {O : Type} (obj : Family → O)
    (hB01 : ∀ fam fam', obj fam = obj fam' ↔ SameContinuation fam fam') (fam fam' : Family) :
    obj fam = obj fam' ↔ (memberPairs fam).Perm (memberPairs fam') :=
  (hB01 fam fam').trans (sameContinuation_iff fam fam')

/-! ## 3. Call 7 as a theorem -/

/-- **3. Call 7 under B01 as written**: what no member-kept record tells apart, as a collection, is one object. -/
theorem under_B01_as_written_call_7_is_a_theorem {O : Type} (obj : Family → O)
    (hB01 : ∀ fam fam', obj fam = obj fam' ↔ SameContinuation fam fam') (fam fam' : Family)
    (h : (memberRecords fam).Perm (memberRecords fam')) : obj fam = obj fam' :=
  (under_B01_as_written_the_held_object_is_its_members_pairs obj hB01 fam fam').2
    (under_member_kept_records_as_a_collection_the_tallies_agree fam fam' h).1

/-! ## 4 and 5. Neither the number nor the tally fixes the object -/

/-- **4.** Under B01 as written, two families of one number are two objects. -/
theorem under_B01_as_written_two_families_of_one_number_are_two_objects :
    ∃ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') ∧ ¬ SameContinuation fam fam' := by
  obtain ⟨fam, fam', hnum, hne, -⟩ :=
    among_families_two_of_least_count_for_their_job_have_one_number_and_different_tallies
  exact ⟨fam, fam', hnum, fun h => hne (tallyOf_eq_of_perm fam fam' ((sameContinuation_iff fam fam').1 h))⟩

/-- **4, said of the end.** "The held object is its number" is false under B01 as written. -/
theorem under_B01_as_written_the_held_object_is_not_its_number {O : Type} (obj : Family → O)
    (hB01 : ∀ fam fam', obj fam = obj fam' ↔ SameContinuation fam fam') :
    ¬ ∀ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam' := by
  intro hend
  obtain ⟨fam, fam', hnum, hne⟩ := under_B01_as_written_two_families_of_one_number_are_two_objects
  exact hne ((hB01 fam fam').1 (hend fam fam' hnum))

/-- **5.** Under B01 as written, two families of one tally, paired differently, are two objects. -/
theorem under_B01_as_written_two_families_of_one_tally_are_two_objects :
    ∃ fam fam' : Family, tallyOf fam = tallyOf fam' ∧ ¬ SameContinuation fam fam' := by
  obtain ⟨fam, fam', ht, hnp⟩ := member_kept_records_see_the_pairing_which_the_tally_does_not
  refine ⟨fam, fam', ht, fun h => hnp ?_⟩
  have hp := (sameContinuation_iff fam fam').1 h
  have e : ∀ g : Family, memberRecords g = (memberPairs g).map
      (fun q => (APFClosedWorld.Occupant.restOrKnockPlace.recordProfile q.1,
        APFClosedWorld.Occupant.restOrKnockPlace.recordProfile q.2)) := by
    intro g
    simp only [memberRecords, memberPairs, List.map_map, Function.comp_def]
  rw [e, e]
  exact hp.map _

/-! ## 6. What the number keeps, and the whole candidate -/

/-- **The candidate, with what it keeps and what it gives up**: under B01 as written, (2) the held object is its
members' pairs as a collection; (3) call 7 is a theorem; (4) the number does not fix the object; (5) nor does the
tally; and (6) two families of one number still agree on every count calls 6 and 12 allow. -/
theorem the_families_end_restated_with_B01_as_written {O : Type} (obj : Family → O)
    (hB01 : ∀ fam fam', obj fam = obj fam' ↔ SameContinuation fam fam') :
    (∀ fam fam' : Family, obj fam = obj fam' ↔ (memberPairs fam).Perm (memberPairs fam')) ∧
    (∀ fam fam' : Family, (memberRecords fam).Perm (memberRecords fam') → obj fam = obj fam') ∧
    (¬ ∀ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam') ∧
    (∃ fam fam' : Family, tallyOf fam = tallyOf fam' ∧ obj fam ≠ obj fam') ∧
    (∀ {ι : Type} (r : ι → Family → Bool),
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
        ∀ fam, r k fam = g (countOne P m fam) (countTwo P fam)) →
      ∀ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') → ∀ k, r k fam = r k fam') := by
  refine ⟨under_B01_as_written_the_held_object_is_its_members_pairs obj hB01,
    under_B01_as_written_call_7_is_a_theorem obj hB01,
    under_B01_as_written_the_held_object_is_not_its_number obj hB01, ?_,
    fun r hc fam fam' h => APFSib.CallSevenOverTheNewWorlds.two_families_of_one_number_agree_on_every_record
      r hc fam fam' h⟩
  obtain ⟨fam, fam', ht, hns⟩ := under_B01_as_written_two_families_of_one_tally_are_two_objects
  exact ⟨fam, fam', ht, fun h => hns ((hB01 fam fam').1 h)⟩

end APFClosedWorld.ContinuationEnd

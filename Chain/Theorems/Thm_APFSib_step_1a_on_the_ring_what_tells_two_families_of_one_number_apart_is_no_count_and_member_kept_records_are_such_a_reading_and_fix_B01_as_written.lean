/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-07; not gated, not reviewed)
name: APFSib_step_1a_on_the_ring_what_tells_two_families_of_one_number_apart_is_no_count_and_member_kept_records_are_such_a_reading_and_fix_B01_as_written
title: Step 1a. On the ring, what tells two families of one number apart is no count; member-kept records are
 such a reading, and on held rings they fix B01 as written
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's PLAN of 2026-12-07 13:12, step 1a ("On the ring, type one statement: a
 reading that tells apart two families of one number is no count, and member-kept records realise such a
 reading. Rows 468, 469 and 471, put in one world"), assigned to this seat by his MSG 148 on the author's
 direction of 13:04; the author to this seat, 13:42: "Proceed". A direction; not a ruling. ON FILE AND USED:
 the ring's end at a place (`the_end_at_a_place_on_the_ring_two_families_of_one_number_are_one_object_by_B01`);
 row 469's `decodeProfile_recordProfile`; row 471's `sameContinuationRing_iff` and its two families of held rings
 of one tally.
status: PROVED, of SUPPLIED data: the family on Spencer-Brown's ring. Nothing is derived from the six inputs.
statement: in words.
 1. On the ring, every count reading of the kind calls 6 and 12 allow agrees on two families of one number.
 2. On held rings, two families' member-kept records agree as collections exactly when the families have one
    continuation profile, B01 as written.
 3. There are two families of held rings, of one tally and so one number, whose member-kept records differ as
    collections.
 4. So a reading that tells two families of one number apart is no function of any count readings of that kind.
 5. Member-kept records are such a reading.
 6. The record dichotomy at the families end, on the ring, in one statement: counts see only the number;
    member-kept records see B01 as written; and they part on two families of one number.
note: What it shows, for route 1. On the chain's own families, there are exactly two kinds of reading in play.
 What is held without a member-kept record is read by counts, and counts see only the number. What tells
 families of one number apart is no count, and member-kept records do it; on held rings they see exactly
 B01 as written. So the families end turns on which records a family keeps, which is call 48 put as a fact
 about records rather than about B01's wording. WHAT IT DOES NOT SHOW. That a family keeps, or does not keep,
 member records: that is the choice the author's call 48 makes. That keeping one is paid for (1b, the
 builder's). Many places. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_MemberKeptRecordsOnTheRingEachHeldRingsCommittedRecordProfileAtItsPairKeptMemberByMember
import Theorems.Thm_APFClosedWorld_record_class_with_member_kept_records_call_7_is_closure_member_by_member_but_two_families_of_one_number_are_then_not_one_so_the_families_end_needs_the_counts
import Theorems.Thm_APFClosedWorld_the_families_end_on_the_ring_with_B01_as_written_a_family_of_held_rings_is_its_members_the_tally_is_a_reading_of_it_and_the_old_ends_fail
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false

namespace APFSib.StepOneAOnTheRing

open APFOne.FamilyOnTheRing APFSib.UnitWays APFSib.MemberRecordsOnTheRing
open APFClosedWorld.ContinuationEndOnTheRing (ringPairs SameContinuationRing)
open APFPaper5.K1.SideAndRing (held)

/-- **1. On the ring, every count reading agrees on two families of one number.** -/
theorem on_the_ring_every_count_reading_agrees_on_two_families_of_one_number
    {ι : Type*} (r : ι → Family → Bool)
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, r k fam = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : ∀ k, r k fam = r k fam' := by
  have e := APFOne.TheFamilyOnTheRing.the_end_at_a_place_on_the_ring_two_families_of_one_number_are_one_object_by_B01
    (O := ι → Bool) (fun g k => r k g) (fun k o => o k) (fun o o' h => funext h) hcounts fam fam' h
  exact fun k => congrFun e k

/-- Reading a member-kept record back gives the member's pairs. -/
theorem ringRecords_decode (fam : Family) :
    (ringRecords fam).map APFClosedWorld.RecordClass.decodePair = ringPairs fam := by
  simp only [ringRecords, List.map_map]
  conv_rhs => rw [← List.map_id (ringPairs fam)]
  refine List.map_congr_left (fun q _ => ?_)
  simp [Function.comp, APFClosedWorld.RecordClass.decodePair,
    APFClosedWorld.RecordClass.decodeProfile_recordProfile]

/-- Member-kept records agree as collections exactly when the members' pairs do. -/
theorem ringRecords_perm_iff (fam fam' : Family) :
    (ringRecords fam).Perm (ringRecords fam') ↔ (ringPairs fam).Perm (ringPairs fam') := by
  constructor
  · intro h
    have := h.map APFClosedWorld.RecordClass.decodePair
    rwa [ringRecords_decode, ringRecords_decode] at this
  · intro h
    exact h.map _

/-- **2. On held rings, member-kept records agree as collections exactly when the families have one continuation
profile, B01 as written.** -/
theorem on_held_rings_member_kept_records_see_B01_as_written (fam fam' : Family)
    (hs : ∀ c ∈ fam, held c.1 ∧ held c.2) (hs' : ∀ c ∈ fam', held c.1 ∧ held c.2) :
    (ringRecords fam).Perm (ringRecords fam') ↔ SameContinuationRing fam fam' := by
  rw [ringRecords_perm_iff, APFClosedWorld.ContinuationEndOnTheRing.sameContinuationRing_iff fam fam' hs hs']

/-- **3. Two families of held rings, of one tally and so one number, whose member-kept records differ.** -/
theorem two_families_of_held_rings_of_one_number_with_different_member_kept_records :
    ∃ fam fam' : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) ∧ (∀ c ∈ fam', held c.1 ∧ held c.2) ∧
      numT (tallyOf fam) = numT (tallyOf fam') ∧ ¬ (ringRecords fam).Perm (ringRecords fam') := by
  obtain ⟨fam, fam', hs, hs', ht, hne⟩ :=
    APFClosedWorld.ContinuationEndOnTheRing.two_families_of_held_rings_of_one_tally_have_two_continuation_profiles
  exact ⟨fam, fam', hs, hs', by rw [ht], fun h => hne ((on_held_rings_member_kept_records_see_B01_as_written
    fam fam' hs hs').mp h)⟩

/-- **4. A reading that tells two families of one number apart is no function of count readings.** -/
theorem a_reading_that_tells_two_families_of_one_number_apart_is_no_count {α : Type*} (R : Family → α)
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) (hR : R fam ≠ R fam') :
    ¬ ∃ (ι : Type) (r : ι → Family → Bool) (g : (ι → Bool) → α),
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g' : ℤ → ℤ → Bool),
        (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
        ∀ fam, r k fam = g' (countOne P m fam) (countTwo P fam)) ∧
      ∀ fam, R fam = g (fun k => r k fam) := by
  rintro ⟨ι, r, g, hc, hg⟩
  apply hR
  rw [hg fam, hg fam', funext (on_the_ring_every_count_reading_agrees_on_two_families_of_one_number r hc fam fam' h)]

/-- **5. Member-kept records, read as a collection, are such a reading: no count readings give them.** -/
theorem member_kept_records_are_no_count :
    ¬ ∃ (ι : Type) (r : ι → Family → Bool)
        (g : (ι → Bool) → Multiset (APFClosedWorld.RecordClass.RecordProfile ×
          APFClosedWorld.RecordClass.RecordProfile)),
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g' : ℤ → ℤ → Bool),
        (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
        ∀ fam, r k fam = g' (countOne P m fam) (countTwo P fam)) ∧
      ∀ fam, Multiset.ofList (ringRecords fam) = g (fun k => r k fam) := by
  obtain ⟨fam, fam', -, -, h, hne⟩ := two_families_of_held_rings_of_one_number_with_different_member_kept_records
  refine a_reading_that_tells_two_families_of_one_number_apart_is_no_count
    (fun f => (Multiset.ofList (ringRecords f))) fam fam' h ?_
  intro e
  exact hne (Multiset.coe_eq_coe.mp e)

/-- **6. The record dichotomy at the families end, on the ring.** Counts see only the number; on held rings
member-kept records see B01 as written; and the two part on two families of one number. -/
theorem the_record_dichotomy_at_the_families_end_on_the_ring :
    (∀ {ι : Type} (r : ι → Family → Bool),
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
        ∀ fam, r k fam = g (countOne P m fam) (countTwo P fam)) →
      ∀ fam fam' : Family, numT (tallyOf fam) = numT (tallyOf fam') → ∀ k, r k fam = r k fam') ∧
    (∀ fam fam' : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) → (∀ c ∈ fam', held c.1 ∧ held c.2) →
      ((ringRecords fam).Perm (ringRecords fam') ↔ SameContinuationRing fam fam')) ∧
    (∃ fam fam' : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) ∧ (∀ c ∈ fam', held c.1 ∧ held c.2) ∧
      numT (tallyOf fam) = numT (tallyOf fam') ∧ ¬ (ringRecords fam).Perm (ringRecords fam')) :=
  ⟨fun r hc fam fam' h => on_the_ring_every_count_reading_agrees_on_two_families_of_one_number r hc fam fam' h,
    on_held_rings_member_kept_records_see_B01_as_written,
    two_families_of_held_rings_of_one_number_with_different_member_kept_records⟩

end APFSib.StepOneAOnTheRing

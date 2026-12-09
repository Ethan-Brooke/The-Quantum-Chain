/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFOne_a_family_with_every_way_reversed_is_unseen_by_its_counts_two_at_a_time_and_turned_over_against_another_tally_so_only_the_common_reverse_is_unseen
title: A family with every way reversed is unseen by its counts two at a time, and turned over against another
 tally; so only the common reverse is unseen
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 22:11 Pacific: "I agree with the calls, proceed
 as asvised", to calls 14 and 15 of this seat's note on pass 379 and to its next step: whether a family and the
 same family with every way reversed are told apart by any record. Recorded as record 111. Rulings used, by
 the records on file: record 110, call 12 (a), a count turns over when either way it reads is reversed (record
 104's condition at the half turn, as row 387, statement 1 shows); record 109's call 6, which record 111 rules
 is 21 November 06:10 HST, 16 November and 19 November 09:43 HST together; B01 at revision 2026-11-28.1 as call
 7 reads it. Imported: row 375 (pass 374), whose statement 4 reads a family's counts through its tally.
status: PROVED, from named hypotheses. (hr) a table on pairs of unit ways turns over when either way is reversed:
 record 110, call 12 (a). (hB01) records that agree on two objects make them one: B01 as call 7 reads it.
 (htwo) every record of the family reads it two ways at a time: a narrowing of call 6, NOT RULED, used only by
 statement 4. Statement 5 is a control on SUPPLIED data. Nothing is derived from the six inputs alone.
statement: in words.
 1. A count of one tally against another is unchanged when every way of both is reversed: the common reverse is
    unseen.
 2. It turns over when every way of one of them alone is reversed.
 3. So a family's count two ways at a time is unchanged when every way of the family is reversed, and its count
    against another tally turns over.
 4. Where every record of a family reads it two ways at a time, a family and one whose tally is its tally with
    every way reversed are one object, by B01.
 5. Control. Against another tally the two are told apart: the overlap meets (hr), and a way's count against
    itself is two, against its reverse minus two.
 6. And reversing that other tally too, nothing tells them apart: the count against it is as it was.
note: What it shows. Your ruling of 21 November 06:10 says what is recorded is the way round of one hold against
 another, not of each by itself. Here that is a theorem about counts: the way round of a family as a whole is
 seen only against another tally, and is unseen when everything it is read against is turned with it. So the
 sign of a family alone is like a quantum state's overall sign, and its sign against another tally like a
 relative sign. By hand, not typed. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_family_of_contexts_at_a_point_holds_a_tally_its_number_the_sum_of_its_members_its_order_unread_and_by_B01_with_counts_one_and_two_ways_at_a_time_the_family_is_its_tally

set_option autoImplicit false

namespace APFOne.TheReversedFamily

open APFOne.FamilyAtAPoint
open APFSib.UnitWays (UWay Tally single oppU overlapU)

/-- **1. A count of one tally against another is unchanged when every way of both is reversed.** -/
theorem the_count_of_one_tally_against_another_is_unchanged_when_every_way_of_both_is_reversed
    (P : UWay → UWay → ℤ)
    (hr : ∀ v v' : UWay, P (oppU v) v' = -P v v' ∧ P v (oppU v') = -P v v')
    (t s : Tally) :
    ∑ v, ∑ v', t (oppU v) * P v v' * s (oppU v') = ∑ v, ∑ v', t v * P v v' * s v' := by
  have hinv : ∀ w : UWay, oppU (oppU w) = w := by decide
  let e : UWay ≃ UWay := ⟨oppU, oppU, hinv, hinv⟩
  have hPP : ∀ v v' : UWay, P (oppU v) (oppU v') = P v v' := fun v v' => by
    rw [(hr v (oppU v')).1, (hr v v').2, neg_neg]
  refine Fintype.sum_equiv e _ _ (fun v => ?_)
  refine Fintype.sum_equiv e _ _ (fun v' => ?_)
  change t (oppU v) * P v v' * s (oppU v') = t (oppU v) * P (oppU v) (oppU v') * s (oppU v')
  rw [hPP]

/-- **2. It turns over when every way of one of them alone is reversed.** -/
theorem it_turns_over_when_every_way_of_one_alone_is_reversed
    (P : UWay → UWay → ℤ)
    (hr : ∀ v v' : UWay, P (oppU v) v' = -P v v' ∧ P v (oppU v') = -P v v')
    (t s : Tally) :
    ∑ v, ∑ v', t (oppU v) * P v v' * s v' = -∑ v, ∑ v', t v * P v v' * s v' := by
  have hinv : ∀ w : UWay, oppU (oppU w) = w := by decide
  let e : UWay ≃ UWay := ⟨oppU, oppU, hinv, hinv⟩
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv e _ _ (fun v => ?_)
  change ∑ v', t (oppU v) * P v v' * s v' = -∑ v', t (oppU v) * P (oppU v) v' * s v'
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun v' _ => ?_)
  rw [(hr v v').1]
  ring

/-- **3. So a family's count two ways at a time is unchanged when every way is reversed, and its count against
another tally turns over.** -/
theorem so_a_familys_count_two_at_a_time_is_unchanged_and_its_count_against_another_tally_turns_over
    (P : UWay → UWay → ℤ)
    (hr : ∀ v v' : UWay, P (oppU v) v' = -P v v' ∧ P v (oppU v') = -P v v')
    (m : Tally) (fam fam' : Family) (h : ∀ v, tallyOf fam' v = tallyOf fam (oppU v)) :
    countTwo P fam' = countTwo P fam ∧ countOne P m fam' = -countOne P m fam := by
  rw [(counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam').1,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam').2,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam).1,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam).2]
  simp only [h]
  exact ⟨the_count_of_one_tally_against_another_is_unchanged_when_every_way_of_both_is_reversed P hr _ _,
    it_turns_over_when_every_way_of_one_alone_is_reversed P hr _ _⟩

/-- **4. Where every record of a family reads it two ways at a time, a family and its reverse are one object.** -/
theorem where_every_record_reads_a_family_two_ways_at_a_time_a_family_and_its_reverse_are_one_by_B01
    {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (htwo : ∀ k, ∃ (P : UWay → UWay → ℤ) (g : ℤ → Bool),
      (∀ v v' : UWay, P (oppU v) v' = -P v v' ∧ P v (oppU v') = -P v v') ∧
        ∀ fam, ρ k (obj fam) = g (countTwo P fam))
    (fam fam' : Family) (h : ∀ v, tallyOf fam' v = tallyOf fam (oppU v)) : obj fam' = obj fam := by
  apply hB01
  intro k
  obtain ⟨P, g, hr, hg⟩ := htwo k
  rw [hg, hg, (so_a_familys_count_two_at_a_time_is_unchanged_and_its_count_against_another_tally_turns_over
    P hr 0 fam fam' h).1]

/-- **5. Control: against another tally the two are told apart.** -/
theorem control_the_overlap_turns_over_when_either_way_is_reversed_and_a_ways_count_against_itself_is_two_and_against_its_reverse_minus_two :
    (∀ v v' : UWay, overlapU (oppU v) v' = -overlapU v v' ∧ overlapU v (oppU v') = -overlapU v v') ∧
      ∑ v, ∑ v', single (true, false, false) v * overlapU v v' * single (true, false, false) v' = 2 ∧
      ∑ v, ∑ v', single (true, false, false) (oppU v) * overlapU v v' * single (true, false, false) v' = -2 := by
  refine ⟨by decide, ?_, ?_⟩ <;>
    simp [Fintype.sum_prod_type, single, overlapU, oppU, APFMark.Inside.signZ]

/-- **6. And reversing that other tally too, the count against it is as it was.** -/
theorem and_reversing_the_other_tally_too_the_count_against_it_is_as_it_was
    (P : UWay → UWay → ℤ)
    (hr : ∀ v v' : UWay, P (oppU v) v' = -P v v' ∧ P v (oppU v') = -P v v')
    (m m' : Tally) (hm : ∀ v, m' v = m (oppU v))
    (fam fam' : Family) (h : ∀ v, tallyOf fam' v = tallyOf fam (oppU v)) :
    countOne P m' fam' = countOne P m fam := by
  rw [(counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m' fam').1,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam).1]
  simp only [h, hm]
  exact the_count_of_one_tally_against_another_is_unchanged_when_every_way_of_both_is_reversed P hr _ _

end APFOne.TheReversedFamily

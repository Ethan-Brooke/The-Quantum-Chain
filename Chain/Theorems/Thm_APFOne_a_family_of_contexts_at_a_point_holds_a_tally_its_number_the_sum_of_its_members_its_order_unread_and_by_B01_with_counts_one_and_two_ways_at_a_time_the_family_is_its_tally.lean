/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFOne_a_family_of_contexts_at_a_point_holds_a_tally_its_number_the_sum_of_its_members_its_order_unread_and_by_B01_with_counts_one_and_two_ways_at_a_time_the_family_is_its_tally
title: A family of contexts at a point holds a tally: its number is the sum of its members', its order is
 unread, and by B01, with counts one and two ways at a time, the family is its tally
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 17:23 Pacific: "Proceed", to try deriving piece
 1a. A direction; not a ruling. Input used: B01 at revision 2026-11-28.1, "A physical object is its admissible
 continuation profile. Physical facts are fixed by that structure.", read as: two objects no record tells
 apart are one. Rulings used, by the records on file: record 107 (a place is the family of contexts at a
 point); 19 November 09:43 HST (what is counted where ways meet is the ways one and two at a time); 20 November
 13:10 HST (numbers add where ways meet); 16 November 16:41 and 19:24 HST (a hold rearranges by a
 permutation, and keeps no record) with B06 as installed. Sib's theorem of 1 December that two modulators read
 as the number of the tally of one way on each heading. Imported: row 373 (pass 373) and Sib's file of that
 theorem.
status: PROVED, of the SUPPLIED family (Def_APFOne_AFamilyOfContextsOfTwoModulatorsAtAPointTheWaysEachHoldsTheTallyTheyHoldAndTheirCountsOneAndTwoWaysAtATime). Statement 5 takes, as named hypotheses: B01 as read
 (hB01); and that every record of the family at a point is some count of its ways one and two at a time
 (hcounts), this seat's reading of 09:43 with record 106 and 16 November ("the turn of one way against another
 becomes a count").
statement: in words.
 1. (one_context_holds_the_tally_of_one_way_on_each_heading) What one context reads is the number of the tally
    of its two ways.
 2. (a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers) The number of the tally a family holds
    is, part by part, the sum of what its members read: numbers add where ways meet.
 3. (the_order_of_a_familys_members_is_not_read) Two families whose members are the same in another order hold
    one tally. A hold rearranges by a permutation, and the tally does not see it.
 4. (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally) A count of a family one way at a
    time against any tally, and two ways at a time, by any table, is the tally's own sum over pairs: it reads
    the family only through its tally.
 5. (so_where_a_familys_records_are_its_counts_by_B01_two_families_of_one_tally_are_one) So where every record
    of the family is such a count, two families of one tally are one object: the family is its tally.
 6. (a_family_of_two_copies_of_one_context_holds_what_one_context_cannot) A family of two copies of one context
    holds a number whose first part is two or minus two, which no one context reads (row 373).
 7. (a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members) A family's tally has as many
    ways on each heading as the family has members.
note: What it shows. Piece 1a, that the place holds a tally, follows once the place is the family (record 107)
 and the family's records are its counts one and two ways at a time (09:43): those counts read only the tally
 (statement 4), so by B01 the family is its tally (statement 5). The number is then what 13:10 says
 (statement 2), and which member is which, or their order, is not read (statements 3 and 4). With rows 366 to
 369, a realized tally is its number. Statement 7 is a limit: families of two-modulator contexts hold tallies
 with as many ways on each heading. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AFamilyOfContextsOfTwoModulatorsAtAPointTheWaysEachHoldsTheTallyTheyHoldAndTheirCountsOneAndTwoWaysAtATime
import Theorems.Thm_APFOne_a_context_of_two_modulators_at_every_point_turns_with_the_grid_point_by_point_alike_everywhere_and_holds_only_one_way_on_each_heading_so_a_sum_of_ways_needs_a_family
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell

set_option autoImplicit false

namespace APFOne.FamilyAtAPoint

open APFMark.Inside (readsCell numOfTwo signZ)
open APFSib.UnitWays (UWay Tally single numT numU countOn)

/-- **1. What one context reads is the number of the tally of its two ways.** -/
theorem one_context_holds_the_tally_of_one_way_on_each_heading (c : APFMark.Inside.St APFMark.Inside.modulator × APFMark.Inside.St APFMark.Inside.modulator) :
    numOfTwo c.1 c.2 = numT (waysOf c) :=
  APFSib.TallyThm.two_modulators_read_as_a_number_are_the_number_of_the_tally_of_one_way_on_each_heading c.1 c.2

/-- **2. The number of a family's tally is, part by part, the sum of what its members read.** -/
theorem a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers (fam : Family) :
    (numT (tallyOf fam)).r = (fam.map fun c => (numOfTwo c.1 c.2).r).sum ∧
      (numT (tallyOf fam)).x = (fam.map fun c => (numOfTwo c.1 c.2).x).sum ∧
      (numT (tallyOf fam)).y = (fam.map fun c => (numOfTwo c.1 c.2).y).sum ∧
      (numT (tallyOf fam)).z = (fam.map fun c => (numOfTwo c.1 c.2).z).sum := by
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
    rw [e, ← one_context_holds_the_tally_of_one_way_on_each_heading c] at *
    simp only [List.map_cons, List.sum_cons]
    exact ⟨by rw [h1, i1], by rw [h2, i2], by rw [h3, i3], by rw [h4, i4]⟩

/-- **3. Two families with the same members in another order hold one tally.** -/
theorem the_order_of_a_familys_members_is_not_read (fam fam' : Family) (h : fam.Perm fam') :
    tallyOf fam = tallyOf fam' :=
  (h.map waysOf).sum_eq

/-- **4. Counts one and two ways at a time read a family only through its tally.** -/
theorem counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally
    (P : UWay → UWay → ℤ) (m : Tally) (fam : Family) :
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
  simp only [lin2 fam]
  exact lin1 fam (tallyOf fam)

/-- **5. Where every record of the family is such a count, two families of one tally are one object.** -/
theorem so_where_a_familys_records_are_its_counts_by_B01_two_families_of_one_tally_are_one
    {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : tallyOf fam = tallyOf fam') : obj fam = obj fam' := by
  apply hB01
  intro k
  obtain ⟨P, m, g, hg⟩ := hcounts k
  rw [hg, hg, (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam).1,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam).2,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam').1,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam').2, h]

/-- **6. A family of two copies of one context holds what no one context reads.** -/
theorem a_family_of_two_copies_of_one_context_holds_what_one_context_cannot (c : APFMark.Inside.St APFMark.Inside.modulator × APFMark.Inside.St APFMark.Inside.modulator) :
    (numT (tallyOf [c, c])).r = 2 ∨ (numT (tallyOf [c, c])).r = -2 := by
  have e := (a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers [c, c]).1
  have s := (APFOne.FieldOfMarks.every_part_a_context_of_two_modulators_reads_is_one_or_minus_one
    (fun _ => c) ⟨0, 0, 0⟩).1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  unfold APFOne.FieldOfMarks.readAt at s
  rw [e]
  rcases s with s | s <;> simp only [s] <;> norm_num

/-- **7. A family's tally has as many ways on each heading as the family has members.** -/
theorem a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members (fam : Family) :
    countOn true (tallyOf fam) = fam.length ∧ countOn false (tallyOf fam) = fam.length := by
  have one : ∀ (c : APFMark.Inside.St APFMark.Inside.modulator × APFMark.Inside.St APFMark.Inside.modulator) (h : Bool), countOn h (waysOf c) = 1 := by
    intro c h
    unfold countOn waysOf
    generalize (readsCell c.1).2 3 = a
    generalize (readsCell c.1).2 7 = b
    generalize (readsCell c.2).2 3 = a'
    generalize (readsCell c.2).2 7 = b'
    cases h <;> cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp [APFSib.TallyThm.sum_uway, single]
  have add : ∀ (h : Bool) (n m : Tally), countOn h (n + m) = countOn h n + countOn h m := by
    intro h n m
    simp only [countOn, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs <;> simp
  induction fam with
  | nil => simp [tallyOf, countOn]
  | cons c fam ih =>
    have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    rw [e, add, add, one, one, ih.1, ih.2]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact ⟨add_comm _ _, add_comm _ _⟩

end APFOne.FamilyAtAPoint

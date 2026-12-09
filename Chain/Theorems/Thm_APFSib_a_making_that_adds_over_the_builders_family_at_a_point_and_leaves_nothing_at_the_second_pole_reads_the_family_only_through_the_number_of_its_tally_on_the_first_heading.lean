/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_a_making_that_adds_over_the_builders_family_at_a_point_and_leaves_nothing_at_the_second_pole_reads_the_family_only_through_the_number_of_its_tally_on_the_first_heading
title: A making that adds over the builder's family at a point, and leaves nothing at the second pole, reads the
 family only through the number of its tally on the first heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 18:00 Pacific: "Proceed", to this seat's next step
 of 17:56: to tie its family theorem to the builder's typed family. A direction; not a ruling. Used as lemmas:
 the builder's row 375 (APFOne.FamilyAtAPoint), statements 2 and 7, on his row 374's definitions; this seat's
 file of 17:56 (APFSib.AMakingReadsAFamilyByItsNumber), statement 1. Rulings behind them, by the records on
 file: record 107; record 109, calls 6 to 8; 19 November 05:56 HST at the second pole. Call 9 is held.
status: PROVED, of the builder's SUPPLIED Family (a list of contexts of two modulators) and tallyOf. Taken as
 hypotheses, and named as in this seat's file of 17:56:
 (L) the making adds over the family's members (mu is one real part of what it leaves from one context, read
     by that context's way on each heading);
 (pole) at a family of two contexts whose first-heading ways are a way and its reverse and whose second-
     heading ways are not, the making of side a leaves nothing.
 Nothing is derived from the six inputs.
statement: in words.
 1. Under L and the pole, two of the builder's families whose tallies' numbers agree on the first heading leave
    the same.
 2. So a family whose tally's number has nothing on the first heading leaves nothing, however many ways it
    holds there.
 3. A family that is not empty holds a way on the first heading, and as many on the second: no family of
    contexts of two modulators holds ways on one heading only.
note: Statement 3 is the builder's row 375, statement 7, said for this purpose: it is why the pole has no
 weaker reading for such families. Not shown: L; that 05:56's second pole is, for a family, where its number
 lies wholly on the second heading; that contexts of one modulator are not members (call 9, held). No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_family_of_contexts_at_a_point_holds_a_tally_its_number_the_sum_of_its_members_its_order_unread_and_by_B01_with_counts_one_and_two_ways_at_a_time_the_family_is_its_tally
import Theorems.Thm_APFSib_a_making_that_adds_over_a_family_of_contexts_of_two_modulators_and_leaves_nothing_where_its_number_is_wholly_on_the_second_heading_reads_the_family_only_through_its_number
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.AMakingReadsTheBuildersFamilyByItsNumber

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFOne.FamilyAtAPoint

/-- 1. Two of the builder's families whose tallies' numbers agree on the first heading leave the same. -/
theorem a_making_that_adds_over_a_family_at_a_point_and_leaves_nothing_at_the_second_pole_reads_it_only_through_its_tallys_number_on_the_first_heading
    (mu : UWay → UWay → ℝ)
    (hpole : ∀ w v v' : UWay, w.1 = true → v.1 = false → v'.1 = false → v' ≠ oppU v →
      mu w v + mu (oppU w) v' = 0)
    (fam fam' : Family)
    (hr : (numT (tallyOf fam)).r = (numT (tallyOf fam')).r)
    (hx : (numT (tallyOf fam)).x = (numT (tallyOf fam')).x) :
    (fam.map (fun c => mu (true, (readsCell c.1).2 3, (readsCell c.1).2 7)
        (false, (readsCell c.2).2 3, (readsCell c.2).2 7))).sum =
      (fam'.map (fun c => mu (true, (readsCell c.1).2 3, (readsCell c.1).2 7)
        (false, (readsCell c.2).2 3, (readsCell c.2).2 7))).sum := by
  have hR : ∀ f : Family,
      ((f.map (fun c => (((true, (readsCell c.1).2 3, (readsCell c.1).2 7) : UWay),
          ((false, (readsCell c.2).2 3, (readsCell c.2).2 7) : UWay)))).map
            (fun c => ((numU c.1).r : ℝ))).sum = (((numT (tallyOf f)).r : ℤ) : ℝ) := by
    intro f
    rw [(a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers f).1]
    induction f with
    | nil => simp
    | cons c t ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [ih]
      simp [numU, numOfTwo]
  have hX : ∀ f : Family,
      ((f.map (fun c => (((true, (readsCell c.1).2 3, (readsCell c.1).2 7) : UWay),
          ((false, (readsCell c.2).2 3, (readsCell c.2).2 7) : UWay)))).map
            (fun c => ((numU c.1).x : ℝ))).sum = (((numT (tallyOf f)).x : ℤ) : ℝ) := by
    intro f
    rw [(a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers f).2.1]
    induction f with
    | nil => simp
    | cons c t ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [ih]
      simp [numU, numOfTwo]
  have hmem : ∀ f : Family, ∀ c ∈ f.map (fun c => (((true, (readsCell c.1).2 3, (readsCell c.1).2 7) : UWay),
          ((false, (readsCell c.2).2 3, (readsCell c.2).2 7) : UWay))), c.1.1 = true ∧ c.2.1 = false := by
    intro f c hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨rfl, rfl⟩
  have h := APFSib.AMakingReadsAFamilyByItsNumber.a_making_that_adds_over_a_family_and_leaves_nothing_at_the_second_pole_reads_the_family_only_through_the_first_headings_number
    mu hpole _ _ (hmem fam) (hmem fam') (by rw [hR, hR, hr]) (by rw [hX, hX, hx])
  rw [List.map_map, List.map_map] at h
  exact h

/-- 2. A family whose tally's number has nothing on the first heading leaves nothing. -/
theorem so_a_family_whose_tallys_number_has_nothing_on_the_first_heading_leaves_nothing_however_many_ways_it_holds_there
    (mu : UWay → UWay → ℝ)
    (hpole : ∀ w v v' : UWay, w.1 = true → v.1 = false → v'.1 = false → v' ≠ oppU v →
      mu w v + mu (oppU w) v' = 0)
    (fam : Family)
    (hr : (numT (tallyOf fam)).r = 0) (hx : (numT (tallyOf fam)).x = 0) :
    (fam.map (fun c => mu (true, (readsCell c.1).2 3, (readsCell c.1).2 7)
        (false, (readsCell c.2).2 3, (readsCell c.2).2 7))).sum = 0 := by
  have e0 := a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers ([] : Family)
  have h := a_making_that_adds_over_a_family_at_a_point_and_leaves_nothing_at_the_second_pole_reads_it_only_through_its_tallys_number_on_the_first_heading
    mu hpole fam [] (by rw [hr, e0.1]; simp) (by rw [hx, e0.2.1]; simp)
  simpa using h

/-- 3. A family that is not empty holds a way on the first heading, and as many on the second. -/
theorem a_family_that_is_not_empty_holds_a_way_on_the_first_heading_and_as_many_on_the_second
    (fam : Family) (h : fam ≠ []) :
    0 < countOn true (tallyOf fam) ∧ countOn true (tallyOf fam) = countOn false (tallyOf fam) := by
  obtain ⟨h1, h2⟩ := a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members fam
  rw [h1, h2]
  refine ⟨?_, rfl⟩
  have hl : 0 < fam.length := List.length_pos_iff.2 h
  exact_mod_cast hl

end APFSib.AMakingReadsTheBuildersFamilyByItsNumber

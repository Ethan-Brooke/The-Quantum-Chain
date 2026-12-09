/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K1_on_Sibs_tallies_a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences_which_are_not_the_two_parts_of_its_number
title: On Sib's tallies, a tally of ways holds on a heading at least the sizes of its two differences, and exactly
 that where it holds no way with its reverse; the two differences are not the two parts of its number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 13:48 Pacific: "proceed". Sib, MSG_sib_093 (13:42):
 her files of 13:29 and 13:42 lean on this seat's "least count is |u| + |v|" of pass 361, by hand there, and
 she asks where it is typed. This seat's note on pass 361 gave u and v as "the two differences the number
 fixes". Her file of 13:29 states it of "the two parts of a tally's number on one heading". Record 106 (each
 held way uses epsilon of its context's capacity) is what makes the count a cost. Imported: row 354
 (APFPaper5.K1.LeastCountTally) and through it row 353 and Sib's tally definitions and theorems.
status: PROVED, of Sib's SUPPLIED tallies. A tally of ways is one with no entry below nought.
statement: in words. On a heading h, the two differences of a tally are n(h,F,F) - n(h,T,T) and
 n(h,F,T) - n(h,T,F).
 1. (the_count_on_a_heading_written_out) The count of ways on a heading is the four entries added.
 2. (a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences) A tally of ways holds on a
    heading at least the size of the first difference and the size of the second, added.
 3. (it_holds_exactly_that_where_it_holds_no_way_with_its_reverse_on_that_heading) Exactly that, where on that
    heading it holds no way together with its reverse.
 4. (the_two_parts_of_the_number_are_the_sum_and_the_difference_of_the_two_differences) The two parts of the
    number on a heading are the two differences added and taken one from the other.
 5. (the_weight_is_twice_the_squares_of_the_two_differences) So on each heading the number's two squares are
    twice the two differences' squares.
 6. (where_no_way_is_held_with_its_reverse_twice_the_count_is_the_sizes_of_the_sum_and_the_difference_of_the_parts)
    Where no way is held with its reverse, twice the count on a heading is the size of the two parts added
    and the size of one taken from the other: the larger part's size, not the two sizes added.
 7. (control_one_way_has_parts_one_and_one_and_holds_one_way) Control: one unit way has parts one and one on
    its heading and holds one way, though the two parts' sizes add to two.
 8. (what_the_knock_the_reverse_and_the_three_reflections_do_to_the_two_differences) On the differences
    (d1, d2): the knock gives (d2, -d1); crossing both outputs, the reverse, gives (-d1, -d2); swapping the two
    outputs of every way gives (d1, -d2); crossing the second output gives (d2, d1); crossing the first gives
    (-d2, -d1). Each keeps the count on every heading.
 9. (two_of_a_way_and_one_of_its_knock_has_differences_two_and_minus_one_three_ways_and_parts_one_and_three)
    Sib's tally of 13:29: two of a way and one of its knock has differences two and minus one, holds three
    ways, and has parts one and three, of squares ten.
note: What it shows. The count Sib's files use is right in the two differences, not in the number's own parts.
 In the parts it is the larger part's size. What is unchanged: off the eight lines, needing three ways, and the
 ties under the knock and the reflections. The size of the weight is halved in the differences: five there is
 ten in the parts. Swapping the two outputs of every way is Sib's mirror (u, -v) on the differences. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K1_on_Sibs_tallies_one_tally_of_each_number_holds_no_way_with_its_reverse_and_where_A2_realizes_the_cheapest_tally_that_does_a_job_it_holds_none_the_job_does_not_read

set_option autoImplicit false

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFSib.TallyThm

namespace APFPaper5.K1.TwoDifferences

/-- **1. The count on a heading, written out.** -/
theorem the_count_on_a_heading_written_out (h : Bool) (n : Tally) :
    countOn h n = n (h, false, false) + n (h, false, true) + n (h, true, false) + n (h, true, true) := by
  cases h <;> simp [countOn, sum_uway] <;> ring

/-- **2. At least the sizes of the two differences.** -/
theorem a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences (h : Bool) (n : Tally)
    (hn : ∀ w, 0 ≤ n w) :
    ((n (h, false, false) - n (h, true, true)).natAbs : ℤ) +
        ((n (h, false, true) - n (h, true, false)).natAbs : ℤ) ≤ countOn h n := by
  rw [the_count_on_a_heading_written_out]
  have h1 := hn (h, false, false)
  have h2 := hn (h, false, true)
  have h3 := hn (h, true, false)
  have h4 := hn (h, true, true)
  omega

/-- **3. Exactly that where it holds no way with its reverse on that heading.** -/
theorem it_holds_exactly_that_where_it_holds_no_way_with_its_reverse_on_that_heading (h : Bool) (n : Tally)
    (hn : ∀ w, 0 ≤ n w) :
    ((n (h, false, false) - n (h, true, true)).natAbs : ℤ) +
        ((n (h, false, true) - n (h, true, false)).natAbs : ℤ) = countOn h n ↔
      (n (h, false, false) = 0 ∨ n (h, true, true) = 0) ∧
        (n (h, false, true) = 0 ∨ n (h, true, false) = 0) := by
  rw [the_count_on_a_heading_written_out]
  have h1 := hn (h, false, false)
  have h2 := hn (h, false, true)
  have h3 := hn (h, true, false)
  have h4 := hn (h, true, true)
  omega

/-- **4. The two parts of the number are the sum and the difference of the two differences.** -/
theorem the_two_parts_of_the_number_are_the_sum_and_the_difference_of_the_two_differences (n : Tally) :
    (numT n).r = (n (true, false, false) - n (true, true, true)) + (n (true, false, true) - n (true, true, false)) ∧
      (numT n).x = (n (true, false, false) - n (true, true, true)) - (n (true, false, true) - n (true, true, false)) ∧
      (numT n).y = (n (false, false, false) - n (false, true, true)) +
        (n (false, false, true) - n (false, true, false)) ∧
      (numT n).z = (n (false, false, false) - n (false, true, true)) -
        (n (false, false, true) - n (false, true, false)) := by
  rw [numT_r, numT_x, numT_y, numT_z]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **5. The two squares of the parts are twice those of the differences.** -/
theorem the_weight_is_twice_the_squares_of_the_two_differences (n : Tally) :
    (numT n).r * (numT n).r + (numT n).x * (numT n).x =
        2 * ((n (true, false, false) - n (true, true, true)) * (n (true, false, false) - n (true, true, true)) +
          (n (true, false, true) - n (true, true, false)) * (n (true, false, true) - n (true, true, false))) ∧
      (numT n).y * (numT n).y + (numT n).z * (numT n).z =
        2 * ((n (false, false, false) - n (false, true, true)) * (n (false, false, false) - n (false, true, true)) +
          (n (false, false, true) - n (false, true, false)) * (n (false, false, true) - n (false, true, false))) := by
  rw [numT_r, numT_x, numT_y, numT_z]
  refine ⟨by ring, by ring⟩

/-- **6. In the number's own parts, twice the count is the sizes of their sum and their difference.** -/
theorem where_no_way_is_held_with_its_reverse_twice_the_count_is_the_sizes_of_the_sum_and_the_difference_of_the_parts
    (n : Tally) (hn : ∀ w, 0 ≤ n w) (hfree : ∀ w, n w = 0 ∨ n (oppU w) = 0) :
    2 * countOn true n = (((numT n).r + (numT n).x).natAbs : ℤ) + (((numT n).r - (numT n).x).natAbs : ℤ) ∧
      2 * countOn false n = (((numT n).y + (numT n).z).natAbs : ℤ) +
        (((numT n).y - (numT n).z).natAbs : ℤ) := by
  rw [the_count_on_a_heading_written_out, the_count_on_a_heading_written_out, numT_r, numT_x, numT_y, numT_z]
  have f1 := hfree (true, false, false)
  have f2 := hfree (true, false, true)
  have f3 := hfree (false, false, false)
  have f4 := hfree (false, false, true)
  simp only [oppU, Bool.not_false, Bool.not_true] at f1 f2 f3 f4
  have g1 := hn (true, false, false)
  have g2 := hn (true, false, true)
  have g3 := hn (true, true, false)
  have g4 := hn (true, true, true)
  have g5 := hn (false, false, false)
  have g6 := hn (false, false, true)
  have g7 := hn (false, true, false)
  have g8 := hn (false, true, true)
  omega

/-- **7. Control: one way has parts one and one and holds one way.** -/
theorem control_one_way_has_parts_one_and_one_and_holds_one_way :
    (numT (single (true, false, false))).r = 1 ∧ (numT (single (true, false, false))).x = 1 ∧
      countOn true (single (true, false, false)) = 1 ∧
      ((numT (single (true, false, false))).r.natAbs : ℤ) + ((numT (single (true, false, false))).x.natAbs : ℤ) = 2 := by
  rw [numT_single]
  refine ⟨by simp [numU, signZ], by simp [numU, signZ], ?_, by simp [numU, signZ]⟩
  rw [the_count_on_a_heading_written_out]
  simp [single]

/-- **8. What the knock, the reverse and the three reflections do to the two differences.** -/
theorem what_the_knock_the_reverse_and_the_three_reflections_do_to_the_two_differences (h : Bool) (n : Tally) :
    let rv : Tally := fun w => n (oppU w)
    let sw : Tally := fun w => n (w.1, w.2.2, w.2.1)
    let c2 : Tally := fun w => n (w.1, w.2.1, !w.2.2)
    let c1 : Tally := fun w => n (w.1, !w.2.1, w.2.2)
    (knockT n (h, false, false) - knockT n (h, true, true) = n (h, false, true) - n (h, true, false) ∧
      knockT n (h, false, true) - knockT n (h, true, false) = -(n (h, false, false) - n (h, true, true))) ∧
    (rv (h, false, false) - rv (h, true, true) = -(n (h, false, false) - n (h, true, true)) ∧
      rv (h, false, true) - rv (h, true, false) = -(n (h, false, true) - n (h, true, false))) ∧
    (sw (h, false, false) - sw (h, true, true) = n (h, false, false) - n (h, true, true) ∧
      sw (h, false, true) - sw (h, true, false) = -(n (h, false, true) - n (h, true, false))) ∧
    (c2 (h, false, false) - c2 (h, true, true) = n (h, false, true) - n (h, true, false) ∧
      c2 (h, false, true) - c2 (h, true, false) = n (h, false, false) - n (h, true, true)) ∧
    (c1 (h, false, false) - c1 (h, true, true) = -(n (h, false, true) - n (h, true, false)) ∧
      c1 (h, false, true) - c1 (h, true, false) = -(n (h, false, false) - n (h, true, true))) := by
  intro rv sw c2 c1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [rv, sw, c2, c1, knockT, oppU, Bool.not_false, Bool.not_true] <;> ring

/-- **8. Each keeps the count on every heading.** -/
theorem the_knock_the_reverse_and_the_three_reflections_keep_the_count (h : Bool) (n : Tally) :
    countOn h (knockT n) = countOn h n ∧
      countOn h (fun w => n (oppU w)) = countOn h n ∧
      countOn h (fun w => n (w.1, w.2.2, w.2.1)) = countOn h n ∧
      countOn h (fun w => n (w.1, w.2.1, !w.2.2)) = countOn h n ∧
      countOn h (fun w => n (w.1, !w.2.1, w.2.2)) = countOn h n := by
  simp only [the_count_on_a_heading_written_out, knockT, oppU, Bool.not_false, Bool.not_true]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **9. Sib's tally of 13:29.** -/
theorem two_of_a_way_and_one_of_its_knock_has_differences_two_and_minus_one_three_ways_and_parts_one_and_three :
    let n : Tally := fun v => 2 * single (true, false, false) v + single (knockU (true, false, false)) v
    n (true, false, false) - n (true, true, true) = 2 ∧ n (true, false, true) - n (true, true, false) = -1 ∧
      countOn true n = 3 ∧ (numT n).r = 1 ∧ (numT n).x = 3 ∧
      (numT n).r * (numT n).r + (numT n).x * (numT n).x = 10 := by
  intro n
  have e1 : n (true, false, false) = 2 := by simp [n, single, knockU]
  have e2 : n (true, false, true) = 0 := by simp [n, single, knockU]
  have e3 : n (true, true, false) = 1 := by simp [n, single, knockU]
  have e4 : n (true, true, true) = 0 := by simp [n, single, knockU]
  have hr : (numT n).r = 1 := by rw [numT_r, e1, e2, e3, e4]; norm_num
  have hx : (numT n).x = 3 := by rw [numT_x, e1, e2, e3, e4]; norm_num
  refine ⟨by rw [e1, e4]; norm_num, by rw [e2, e3]; norm_num, ?_, hr, hx, by rw [hr, hx]; norm_num⟩
  rw [the_count_on_a_heading_written_out, e1, e2, e3, e4]
  norm_num

end APFPaper5.K1.TwoDifferences

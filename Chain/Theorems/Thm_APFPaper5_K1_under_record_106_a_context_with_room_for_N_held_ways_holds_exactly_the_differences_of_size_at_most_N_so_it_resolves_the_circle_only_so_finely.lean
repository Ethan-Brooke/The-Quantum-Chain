/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K1_under_record_106_a_context_with_room_for_N_held_ways_holds_exactly_the_differences_of_size_at_most_N_so_it_resolves_the_circle_only_so_finely
title: Under record 106, a context with room for N held ways holds on a heading exactly the differences of size at
 most N; so it resolves the circle only so finely, and only a family whose room has no bound holds every direction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 14:07 Pacific, quoting this seat's line of 14:06
 ("each context holds the circle only to a fineness of C/ε ways. A direction off the eight lines needs at least 3
 ways, and finer points of the circle need more. The full circle exists only across the family of contexts. That
 matches record 105 and Sib's suggestion that the tally and the circle are one import."): "this is so interesting
 - lets follow it...". A direction; not a ruling. Record 106 (each held way uses epsilon of its context's capacity)
 enters as a room of N held ways, N being the capacity over epsilon. Record 105 (the circle stays a named import).
 Row 358 (APFPaper5.K1.TwoDifferences) is imported. The builder's two-part product gmul (Def_APFPaper6_TurnRule)
 is imported. On file and cited, not imported: Sib's rows 356 and 357 of today (fewer than three ways stay on the
 eight lines; the turn of a number against its mirror is its square over its weight); Sib's file of 2026-11-27 on
 K3's clauses 16, 17, 19 and 20 read to any fineness (the counts of the three-four-five turn come near every point
 of the circle).
status: PROVED, of Sib's SUPPLIED tallies, with the room N given. A tally of ways is one with no entry below
 nought. That the room is the capacity over epsilon is record 106 read by this seat.
statement: in words. On a heading h the two differences of a tally are n(h,F,F) - n(h,T,T) and n(h,F,T) -
 n(h,T,F).
 1. (in_a_room_of_N_ways_a_heading_holds_exactly_the_differences_of_size_at_most_N) Some tally of ways with at
    most N ways on h has differences (a, b) exactly when |a| + |b| is at most N.
 2. (in_a_room_of_one_way_the_differences_lie_on_an_axis) With room for one way, one difference is nought.
 3. (in_a_room_of_two_ways_the_differences_lie_on_the_eight_lines) With room for two, the differences lie on
    the eight lines.
 4. (in_a_room_of_three_ways_differences_off_the_eight_lines_are_held) With room for three, two and one is held,
    and it is off the eight lines.
 5. (no_room_of_N_ways_holds_the_direction_of_one_and_N) No tally with at most N ways on h has differences a
    multiple of (1, N) other than nought. So no context of bounded room holds every direction.
 6. (across_a_family_whose_room_has_no_bound_every_pair_of_differences_is_held_in_some_context) Where the room
    across a family has no bound, every pair of differences is held in some context.
 7. (the_powers_of_two_and_one_to_the_fourth_need_three_seven_thirteen_and_thirty_one_ways) Two and one to the
    powers one to four are (2, 1), (3, 4), (2, 11) and (-7, 24); they need 3, 7, 13 and 31 ways; and each is held
    in a room exactly when the room is at least that.
note: What it shows. Read with Sib's row 357 (the turn of a number against its mirror is its square over its
 weight), the points of the circle a context can reach as such turns come from the differences it can hold: room 1
 gives only half turns, room 2 the quarter turns, room 3 the first three-four-five turn. The k-th count of that turn
 is the turn of two and one to the k against its mirror, so it needs the room of 7.1's sizes; by machine, rooms 3,
 7, 13, 31 and 79 are the first to reach counts 1 to 5. Not typed here: that only multiples of two and one to the k
 give its k-th count. So in one context the turn that never comes back is seen only a few times; it never comes
 back only across the family. The full circle, as a continuum, is reached only as a limit across the family: that
 is what stays the named import of record 105. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K1_on_Sibs_tallies_a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences_which_are_not_the_two_parts_of_its_number
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.UnitWays APFSib.TallyThm APFPaper5.K1.TwoDifferences

namespace APFPaper5.K1.CircleToTheRoom

/-- **1. In a room of N ways a heading holds exactly the differences of size at most N.** -/
theorem in_a_room_of_N_ways_a_heading_holds_exactly_the_differences_of_size_at_most_N (h : Bool) (a b N : ℤ) :
    (∃ n : Tally, (∀ w, 0 ≤ n w) ∧ countOn h n ≤ N ∧
        n (h, false, false) - n (h, true, true) = a ∧ n (h, false, true) - n (h, true, false) = b) ↔
      (a.natAbs : ℤ) + (b.natAbs : ℤ) ≤ N := by
  constructor
  · rintro ⟨n, hn, hroom, e1, e2⟩
    have hb := a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences h n hn
    rw [e1, e2] at hb
    exact le_trans hb hroom
  · intro hab
    let n : Tally := fun w => if w.1 = h then
        (if w.2 = (false, false) then (a.toNat : ℤ) else if w.2 = (true, true) then ((-a).toNat : ℤ)
          else if w.2 = (false, true) then (b.toNat : ℤ) else ((-b).toNat : ℤ)) else 0
    have e1 : n (h, false, false) = (a.toNat : ℤ) := by simp [n]
    have e2 : n (h, true, true) = ((-a).toNat : ℤ) := by simp [n]
    have e3 : n (h, false, true) = (b.toNat : ℤ) := by simp [n]
    have e4 : n (h, true, false) = ((-b).toNat : ℤ) := by simp [n]
    refine ⟨n, fun w => ?_, ?_, ?_, ?_⟩
    · simp only [n]
      split_ifs <;> omega
    · rw [the_count_on_a_heading_written_out, e1, e2, e3, e4]
      omega
    · rw [e1, e2]
      omega
    · rw [e3, e4]
      omega

/-- **2. With room for one way, one difference is nought.** -/
theorem in_a_room_of_one_way_the_differences_lie_on_an_axis (h : Bool) (n : Tally) (hn : ∀ w, 0 ≤ n w)
    (hroom : countOn h n ≤ 1) :
    (n (h, false, false) - n (h, true, true)) * (n (h, false, true) - n (h, true, false)) = 0 := by
  have hb := a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences h n hn
  generalize n (h, false, false) - n (h, true, true) = u at *
  generalize n (h, false, true) - n (h, true, false) = v at *
  have hu1 : -1 ≤ u := by omega
  have hu2 : u ≤ 1 := by omega
  have hv1 : -1 ≤ v := by omega
  have hv2 : v ≤ 1 := by omega
  interval_cases u <;> interval_cases v <;> omega

/-- **3. With room for two ways, the differences lie on the eight lines.** -/
theorem in_a_room_of_two_ways_the_differences_lie_on_the_eight_lines (h : Bool) (n : Tally)
    (hn : ∀ w, 0 ≤ n w) (hroom : countOn h n ≤ 2) :
    let u := n (h, false, false) - n (h, true, true)
    let v := n (h, false, true) - n (h, true, false)
    u * v * (u * u - v * v) = 0 := by
  intro u v
  have hb := a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences h n hn
  change (u.natAbs : ℤ) + (v.natAbs : ℤ) ≤ countOn h n at hb
  clear_value u v
  have hu1 : -2 ≤ u := by omega
  have hu2 : u ≤ 2 := by omega
  have hv1 : -2 ≤ v := by omega
  have hv2 : v ≤ 2 := by omega
  interval_cases u <;> interval_cases v <;> omega

/-- **4. With room for three ways, two and one is held, off the eight lines.** -/
theorem in_a_room_of_three_ways_differences_off_the_eight_lines_are_held (h : Bool) :
    (∃ n : Tally, (∀ w, 0 ≤ n w) ∧ countOn h n ≤ 3 ∧
        n (h, false, false) - n (h, true, true) = 2 ∧ n (h, false, true) - n (h, true, false) = 1) ∧
      (2 : ℤ) * 1 * (2 * 2 - 1 * 1) ≠ 0 :=
  ⟨(in_a_room_of_N_ways_a_heading_holds_exactly_the_differences_of_size_at_most_N h 2 1 3).2 (by decide),
    by decide⟩

/-- **5. No room of N ways holds the direction of (1, N).** -/
theorem no_room_of_N_ways_holds_the_direction_of_one_and_N (h : Bool) (N : ℕ) (n : Tally) (hn : ∀ w, 0 ≤ n w)
    (hroom : countOn h n ≤ N) (k : ℤ) (hk : k ≠ 0) :
    ¬ (n (h, false, false) - n (h, true, true) = k ∧ n (h, false, true) - n (h, true, false) = k * N) := by
  rintro ⟨e1, e2⟩
  have hb := a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences h n hn
  rw [e1, e2] at hb
  have hm : ((k * (N : ℤ)).natAbs : ℤ) = (k.natAbs : ℤ) * N := by
    rw [Int.natAbs_mul]
    push_cast
    simp
  have hk1 : (1 : ℤ) ≤ (k.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hk
  have hN : (0 : ℤ) ≤ N := by exact_mod_cast Nat.zero_le N
  rw [hm] at hb
  nlinarith

/-- **6. Across a family whose room has no bound, every pair of differences is held somewhere.** -/
theorem across_a_family_whose_room_has_no_bound_every_pair_of_differences_is_held_in_some_context
    {Ctx : Type} (room : Ctx → ℤ) (hroom : ∀ B : ℤ, ∃ g, B ≤ room g) (h : Bool) (a b : ℤ) :
    ∃ g : Ctx, ∃ n : Tally, (∀ w, 0 ≤ n w) ∧ countOn h n ≤ room g ∧
      n (h, false, false) - n (h, true, true) = a ∧ n (h, false, true) - n (h, true, false) = b := by
  obtain ⟨g, hg⟩ := hroom ((a.natAbs : ℤ) + (b.natAbs : ℤ))
  exact ⟨g, (in_a_room_of_N_ways_a_heading_holds_exactly_the_differences_of_size_at_most_N h a b (room g)).2 hg⟩

/-- **7. Two and one to the powers one to four, and the rooms they need.** -/
theorem the_powers_of_two_and_one_to_the_fourth_need_three_seven_thirteen_and_thirty_one_ways :
    APFPaper6.TurnRule.gmul (2, 1) (2, 1) = (3, 4) ∧ APFPaper6.TurnRule.gmul (3, 4) (2, 1) = (2, 11) ∧
      APFPaper6.TurnRule.gmul (2, 11) (2, 1) = (-7, 24) ∧
      ((2 : ℤ).natAbs : ℤ) + ((1 : ℤ).natAbs : ℤ) = 3 ∧ ((3 : ℤ).natAbs : ℤ) + ((4 : ℤ).natAbs : ℤ) = 7 ∧
      ((2 : ℤ).natAbs : ℤ) + ((11 : ℤ).natAbs : ℤ) = 13 ∧ ((-7 : ℤ).natAbs : ℤ) + ((24 : ℤ).natAbs : ℤ) = 31 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end APFPaper5.K1.CircleToTheRoom

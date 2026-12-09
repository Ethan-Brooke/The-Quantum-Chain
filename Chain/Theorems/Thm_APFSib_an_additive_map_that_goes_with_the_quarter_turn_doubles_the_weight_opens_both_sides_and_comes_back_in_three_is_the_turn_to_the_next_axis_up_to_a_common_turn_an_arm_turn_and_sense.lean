/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_an_additive_map_that_goes_with_the_quarter_turn_doubles_the_weight_opens_both_sides_and_comes_back_in_three_is_the_turn_to_the_next_axis_up_to_a_common_turn_an_arm_turn_and_sense
title: Why the turn to the next axis has its form: five named properties fix it up to three freedoms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The turn to the next axis is the builder's, of 19 November (relay, "the number as laid along the next
 axis"). It is SUPPLIED there. The author's ruling of 19 November 13:31 HST is that a way holds one two-part
 number at a place, read along each of the three axes; the record of that ruling says the rule itself and the
 order of the axes are the builder's step. The builder proved of his turn that it is one record of the one-axis
 rule in place, doubles the weight, leaves both sides open after a gain, and comes back in three. This file runs
 the other way. It takes five properties as named hypotheses and shows which maps have them. Nothing is derived
 from the inputs. None of the five is derived here.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. 1. If f is additive and goes with the quarter turn, it is an operation on a way: it is
 fixed by what it makes of the unit number on each heading. 2. If moreover f doubles the weight, leaves the unit
 number on each heading with both sides open, and done three times brings the unit number on the heading with
 the axis back wholly onto that heading, then f is one of thirty-two operations, named by a unit c, a unit d and
 a sense. 3. Each of the thirty-two is the turn to the next axis with the part against multiplied by the
 conjugate of d before and by d after, the whole then multiplied by c; and, for the other sense, with the part
 against turned over first. Each of the thirty-two has the five properties. 4. The turn to the next axis itself
 is the one with c one, d one and the first sense. 5. None of the thirty-two is free of the quarter turn: no
 operation with the three properties of 2 sends both unit numbers to numbers whose second and fourth parts are
 nought. 6. A control. The meeting and parting with no arm turn doubles the weight and leaves both sides open,
 and done three times does not bring the first heading back.
note: What this is not. It does not say the five properties hold of the world, or follow from the inputs. It
 does not say the thirty-two are thirty-two different maps. It does not choose among them: the common turn, the
 arm turn and the sense stay free. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFSib.Links

namespace APFSib.NextAxisForm

/-- Two whole numbers whose squares sum to one are one of the four units. -/
theorem two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units (a b : ℤ) (h : a ^ 2 + b ^ 2 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1)]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
  interval_cases a <;> interval_cases b <;> simp_all

/-- Where one of two whole numbers is not nought, their squares sum to one or more. -/
theorem where_one_of_two_whole_numbers_is_not_nought_their_squares_sum_to_one_or_more (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : 1 ≤ a ^ 2 + b ^ 2 := by
  rcases h with h | h
  · have : 0 < a ^ 2 := by positivity
    linarith [sq_nonneg b]
  · have : 0 < b ^ 2 := by positivity
    linarith [sq_nonneg a]

/-- 1. An additive map sends nought to nought. -/
theorem an_additive_map_sends_nought_to_nought (f : Num4 → Num4) (hA : ∀ p q, f (nadd p q) = nadd (f p) (f q)) :
    f ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  have h := hA ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
  have e : nadd ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ = (⟨0, 0, 0, 0⟩ : Num4) := by ext <;> simp [nadd]
  rw [e] at h
  have hr := congrArg Num4.r h
  have hx := congrArg Num4.x h
  have hy := congrArg Num4.y h
  have hz := congrArg Num4.z h
  simp only [nadd] at hr hx hy hz
  ext
  · show (f ⟨0, 0, 0, 0⟩).r = 0
    omega
  · show (f ⟨0, 0, 0, 0⟩).x = 0
    omega
  · show (f ⟨0, 0, 0, 0⟩).y = 0
    omega
  · show (f ⟨0, 0, 0, 0⟩).z = 0
    omega

/-- 1. An additive map carries whole multiples. -/
theorem an_additive_map_carries_whole_multiples (f : Num4 → Num4) (hA : ∀ p q, f (nadd p q) = nadd (f p) (f q)) (k : ℤ) (v : Num4) :
    f (cmul k 0 v) = cmul k 0 (f v) := by
  induction k using Int.induction_on with
  | zero =>
    have e : cmul 0 0 v = ⟨0, 0, 0, 0⟩ := by ext <;> simp [cmul]
    rw [e, an_additive_map_sends_nought_to_nought f hA]
    ext <;> simp [cmul]
  | succ k ih =>
    have e : cmul ((k : ℤ) + 1) 0 v = nadd (cmul (k : ℤ) 0 v) v := by
      ext <;> simp [cmul, nadd] <;> ring
    rw [e, hA, ih]
    ext <;> simp [cmul, nadd] <;> ring
  | pred k ih =>
    have e : cmul (-(k : ℤ)) 0 v = nadd (cmul (-(k : ℤ) - 1) 0 v) v := by
      ext <;> simp [cmul, nadd] <;> ring
    have h := hA (cmul (-(k : ℤ) - 1) 0 v) v
    rw [← e, ih] at h
    have hr := congrArg Num4.r h
    have hx := congrArg Num4.x h
    have hy := congrArg Num4.y h
    have hz := congrArg Num4.z h
    simp only [nadd, cmul] at hr hx hy hz
    ext <;> simp only [cmul] <;> linarith

/-- 1. An additive map that goes with the quarter turn is an operation on a way: it is fixed by what it makes of
the unit number on each heading. -/
theorem an_additive_map_that_goes_with_the_quarter_turn_is_an_operation_on_a_way (f : Num4 → Num4) (hA : ∀ p q, f (nadd p q) = nadd (f p) (f q))
    (hQ : ∀ q, f (iTurn q) = iTurn (f q)) (q : Num4) :
    f q = opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q := by
  have e : q = nadd (nadd (cmul q.r 0 ⟨1, 0, 0, 0⟩) (cmul q.x 0 (iTurn ⟨1, 0, 0, 0⟩)))
      (nadd (cmul q.y 0 ⟨0, 0, 1, 0⟩) (cmul q.z 0 (iTurn ⟨0, 0, 1, 0⟩))) := by
    ext <;> simp [cmul, nadd, iTurn, turnInPlace, qmul]
  conv_lhs => rw [e]
  rw [hA, hA, hA, an_additive_map_carries_whole_multiples f hA, an_additive_map_carries_whole_multiples f hA, an_additive_map_carries_whole_multiples f hA, an_additive_map_carries_whole_multiples f hA, hQ, hQ]
  ext <;> simp [opOn, cmul, nadd, iTurn, turnInPlace, qmul] <;> ring


/-- 2. An operation on a way that doubles the weight, leaves the unit number on each heading with both sides open,
and done three times brings the unit number on the heading with the axis back wholly onto that heading, is one
of thirty-two. -/
theorem an_operation_on_a_way_that_doubles_the_weight_opens_both_sides_and_brings_the_first_heading_back_in_three_is_one_of_thirty_two (A B : Num4)
    (hW : ∀ q, weight (opOn A B q) = 2 * weight q)
    (hO : SideOpen true A ∧ SideOpen false A ∧ SideOpen true B ∧ SideOpen false B)
    (hT : partOn false (opOn A B (opOn A B (opOn A B ⟨1, 0, 0, 0⟩))) = ⟨0, 0, 0, 0⟩) :
    ∃ c1 c2 d1 d2 : ℤ, ∃ s : Bool, c1 ^ 2 + c2 ^ 2 = 1 ∧ d1 ^ 2 + d2 ^ 2 = 1 ∧
      A = cmul c1 c2 ⟨1, 0, d1, d2⟩ ∧
      B = cmul c1 c2 (cmul 0 (if s then 1 else -1) ⟨d1, -d2, -1, 0⟩) := by
  obtain ⟨ar, ax, ay, az⟩ := A
  obtain ⟨br, bx, b3, bz⟩ := B
  obtain ⟨o1, o2, o3, o4⟩ := hO
  have h1 := hW ⟨1, 0, 0, 0⟩
  have h2 := hW ⟨0, 0, 1, 0⟩
  have h3 := hW ⟨1, 0, 1, 0⟩
  have h4 := hW ⟨1, 0, 0, 1⟩
  have hTy := congrArg Num4.y hT
  have hTz := congrArg Num4.z hT
  have p1 := where_one_of_two_whole_numbers_is_not_nought_their_squares_sum_to_one_or_more ar ax o1
  have p2 := where_one_of_two_whole_numbers_is_not_nought_their_squares_sum_to_one_or_more ay az o2
  have p3 := where_one_of_two_whole_numbers_is_not_nought_their_squares_sum_to_one_or_more br bx o3
  have p4 := where_one_of_two_whole_numbers_is_not_nought_their_squares_sum_to_one_or_more b3 bz o4
  have e1 : ar ^ 2 + ax ^ 2 + ay ^ 2 + az ^ 2 = 2 := by
    simp only [opOn, cmul, nadd, weight] at h1
    linarith
  have e2 : br ^ 2 + bx ^ 2 + b3 ^ 2 + bz ^ 2 = 2 := by
    simp only [opOn, cmul, nadd, weight] at h2
    linarith
  clear h1 h2 hW hT
  refine ⟨ar, ax, ar * ay + ax * az, ar * az - ax * ay, ?_⟩
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units ar ax (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units ay az (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units br bx (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units b3 bz (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first
    | exact absurd h3 (by decide)
    | exact absurd h4 (by decide)
    | exact absurd hTy (by decide)
    | exact absurd hTz (by decide)
    | exact ⟨true, by decide, by decide, Num4.ext (by decide) (by decide) (by decide) (by decide),
        Num4.ext (by decide) (by decide) (by decide) (by decide)⟩
    | exact ⟨false, by decide, by decide, Num4.ext (by decide) (by decide) (by decide) (by decide),
        Num4.ext (by decide) (by decide) (by decide) (by decide)⟩

/-- 3. Each of the thirty-two is the turn to the next axis between arm turns, then a common turn; for the other
sense the part against is turned over first. -/
theorem each_of_the_thirty_two_is_the_turn_to_the_next_axis_between_arm_turns_then_a_common_turn_with_the_part_against_turned_over_first_for_the_other_sense
    (c1 c2 d1 d2 : ℤ) (s : Bool) (hc : c1 ^ 2 + c2 ^ 2 = 1) (hd : d1 ^ 2 + d2 ^ 2 = 1) (q : Num4) :
    opOn (cmul c1 c2 ⟨1, 0, d1, d2⟩) (cmul c1 c2 (cmul 0 (if s then 1 else -1) ⟨d1, -d2, -1, 0⟩)) q =
      cmul c1 c2 (opOn ⟨1, 0, 0, 0⟩ ⟨0, 0, d1, d2⟩
        (relay (opOn ⟨1, 0, 0, 0⟩ ⟨0, 0, d1, -d2⟩
          (if s then q else ⟨q.r, q.x, -q.y, -q.z⟩)))) := by
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units c1 c2 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units d1 d2 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  cases s <;>
  (ext <;> simp [relay, opOn, cmul, nadd] <;> ring)

/-- 3. Each of the thirty-two doubles the weight, leaves both unit numbers with both sides open, and done three
times brings the first heading back. -/
theorem each_of_the_thirty_two_doubles_the_weight_opens_both_sides_and_brings_the_first_heading_back_in_three
    (c1 c2 d1 d2 : ℤ) (s : Bool) (hc : c1 ^ 2 + c2 ^ 2 = 1) (hd : d1 ^ 2 + d2 ^ 2 = 1) :
    (∀ q, weight (opOn (cmul c1 c2 ⟨1, 0, d1, d2⟩) (cmul c1 c2 (cmul 0 (if s then 1 else -1) ⟨d1, -d2, -1, 0⟩)) q) = 2 * weight q) ∧
    (SideOpen true (cmul c1 c2 ⟨1, 0, d1, d2⟩) ∧ SideOpen false (cmul c1 c2 ⟨1, 0, d1, d2⟩) ∧ SideOpen true (cmul c1 c2 (cmul 0 (if s then 1 else -1) ⟨d1, -d2, -1, 0⟩)) ∧ SideOpen false (cmul c1 c2 (cmul 0 (if s then 1 else -1) ⟨d1, -d2, -1, 0⟩))) ∧
    partOn false (opOn (cmul c1 c2 ⟨1, 0, d1, d2⟩) (cmul c1 c2 (cmul 0 (if s then 1 else -1) ⟨d1, -d2, -1, 0⟩)) (opOn (cmul c1 c2 ⟨1, 0, d1, d2⟩) (cmul c1 c2 (cmul 0 (if s then 1 else -1) ⟨d1, -d2, -1, 0⟩)) (opOn (cmul c1 c2 ⟨1, 0, d1, d2⟩) (cmul c1 c2 (cmul 0 (if s then 1 else -1) ⟨d1, -d2, -1, 0⟩)) ⟨1, 0, 0, 0⟩))) = ⟨0, 0, 0, 0⟩ := by
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units c1 c2 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units d1 d2 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  cases s <;>
  refine ⟨fun q => ?_, ⟨by simp [SideOpen, cmul], by simp [SideOpen, cmul], by simp [SideOpen, cmul],
    by simp [SideOpen, cmul]⟩, Num4.ext (by decide) (by decide) (by decide) (by decide)⟩ <;>
  (simp [opOn, cmul, nadd, weight]; ring)

/-- 4. The turn to the next axis is the operation with c one, d one and the first sense. -/
theorem the_turn_to_the_next_axis_is_the_one_of_the_thirty_two_with_no_common_turn_no_arm_turn_and_the_first_sense
    (q : Num4) :
    relay q = opOn (cmul 1 0 ⟨1, 0, 1, 0⟩) (cmul 1 0 (cmul 0 (if true then 1 else -1) ⟨1, -0, -1, 0⟩)) q := by
  ext <;> simp [relay, opOn, cmul, nadd] <;> ring

/-- 2 and 3 together, for a map. An additive map that goes with the quarter turn, doubles the weight, leaves the
unit number on each heading with both sides open, and comes back in three, is the turn to the next axis up to a
common turn, an arm turn and the sense. -/
theorem an_additive_map_that_goes_with_the_quarter_turn_doubles_the_weight_opens_both_sides_and_comes_back_in_three_is_the_turn_to_the_next_axis_up_to_three_freedoms
    (f : Num4 → Num4) (hA : ∀ p q, f (nadd p q) = nadd (f p) (f q))
    (hQ : ∀ q, f (iTurn q) = iTurn (f q))
    (hW : ∀ q, weight (f q) = 2 * weight q)
    (hO : SideOpen true (f ⟨1, 0, 0, 0⟩) ∧ SideOpen false (f ⟨1, 0, 0, 0⟩) ∧
      SideOpen true (f ⟨0, 0, 1, 0⟩) ∧ SideOpen false (f ⟨0, 0, 1, 0⟩))
    (hT : partOn false (f (f (f ⟨1, 0, 0, 0⟩))) = ⟨0, 0, 0, 0⟩) :
    ∃ c1 c2 d1 d2 : ℤ, ∃ s : Bool, c1 ^ 2 + c2 ^ 2 = 1 ∧ d1 ^ 2 + d2 ^ 2 = 1 ∧
      ∀ q, f q =
      cmul c1 c2 (opOn ⟨1, 0, 0, 0⟩ ⟨0, 0, d1, d2⟩
        (relay (opOn ⟨1, 0, 0, 0⟩ ⟨0, 0, d1, -d2⟩
          (if s then q else ⟨q.r, q.x, -q.y, -q.z⟩)))) := by
  have hf := an_additive_map_that_goes_with_the_quarter_turn_is_an_operation_on_a_way f hA hQ
  have hT' : partOn false (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩)
      (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) ⟨1, 0, 0, 0⟩))) = ⟨0, 0, 0, 0⟩ := by
    rw [← hf, ← hf, ← hf]
    exact hT
  obtain ⟨c1, c2, d1, d2, s, hc, hd, hAe, hBe⟩ := an_operation_on_a_way_that_doubles_the_weight_opens_both_sides_and_brings_the_first_heading_back_in_three_is_one_of_thirty_two
    (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (fun q => by rw [← hf q]; exact hW q) hO hT'
  refine ⟨c1, c2, d1, d2, s, hc, hd, fun q => ?_⟩
  rw [hf q, hAe, hBe]
  exact each_of_the_thirty_two_is_the_turn_to_the_next_axis_between_arm_turns_then_a_common_turn_with_the_part_against_turned_over_first_for_the_other_sense c1 c2 d1 d2 s hc hd q

/-- 4. The turn to the next axis has the five properties. -/
theorem the_turn_to_the_next_axis_is_additive_goes_with_the_quarter_turn_doubles_the_weight_opens_both_sides_and_comes_back_in_three :
    (∀ p q, relay (nadd p q) = nadd (relay p) (relay q)) ∧ (∀ q, relay (iTurn q) = iTurn (relay q)) ∧
    (∀ q, weight (relay q) = 2 * weight q) ∧
    (SideOpen true (relay ⟨1, 0, 0, 0⟩) ∧ SideOpen false (relay ⟨1, 0, 0, 0⟩) ∧
      SideOpen true (relay ⟨0, 0, 1, 0⟩) ∧ SideOpen false (relay ⟨0, 0, 1, 0⟩)) ∧
    partOn false (relay (relay (relay ⟨1, 0, 0, 0⟩))) = ⟨0, 0, 0, 0⟩ := by
  refine ⟨fun p q => ?_, fun q => ?_, fun q => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext <;> simp [relay, nadd] <;> ring
  · ext <;> simp [relay, iTurn, turnInPlace, qmul] <;> ring
  · simp [relay, weight]; ring
  · simp [SideOpen, relay]
  · simp [SideOpen, relay]
  · simp [SideOpen, relay]
  · simp [SideOpen, relay]
  · ext <;> simp [relay, partOn]

/-- 5. None of the thirty-two is free of the quarter turn: no operation with the three properties sends both unit
numbers to numbers whose second and fourth parts are nought. -/
theorem no_operation_on_a_way_that_doubles_the_weight_opens_both_sides_and_comes_back_in_three_is_free_of_the_quarter_turn
    (A B : Num4)
    (hW : ∀ q, weight (opOn A B q) = 2 * weight q)
    (hO : SideOpen true A ∧ SideOpen false A ∧ SideOpen true B ∧ SideOpen false B)
    (hT : partOn false (opOn A B (opOn A B (opOn A B ⟨1, 0, 0, 0⟩))) = ⟨0, 0, 0, 0⟩) :
    ¬ (A.x = 0 ∧ A.z = 0 ∧ B.x = 0 ∧ B.z = 0) := by
  obtain ⟨c1, c2, d1, d2, s, hc, hd, rfl, rfl⟩ := an_operation_on_a_way_that_doubles_the_weight_opens_both_sides_and_brings_the_first_heading_back_in_three_is_one_of_thirty_two A B hW hO hT
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units c1 c2 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases two_whole_numbers_whose_squares_sum_to_one_are_one_of_the_four_units d1 d2 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  cases s <;> decide

/-- 6. A control. The meeting and parting with no arm turn doubles the weight and leaves both sides open, and done
three times does not bring the first heading back. -/
theorem the_meeting_and_parting_with_no_arm_turn_doubles_the_weight_and_opens_both_sides_and_does_not_come_back_in_three :
    (∀ q, weight (opOn ⟨1, 0, 1, 0⟩ ⟨1, 0, -1, 0⟩ q) = 2 * weight q) ∧
    (SideOpen true ⟨1, 0, 1, 0⟩ ∧ SideOpen false ⟨1, 0, 1, 0⟩ ∧
      SideOpen true ⟨1, 0, -1, 0⟩ ∧ SideOpen false ⟨1, 0, -1, 0⟩) ∧
    partOn false (opOn ⟨1, 0, 1, 0⟩ ⟨1, 0, -1, 0⟩ (opOn ⟨1, 0, 1, 0⟩ ⟨1, 0, -1, 0⟩
      (opOn ⟨1, 0, 1, 0⟩ ⟨1, 0, -1, 0⟩ ⟨1, 0, 0, 0⟩))) ≠ ⟨0, 0, 0, 0⟩ := by
  refine ⟨fun q => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [opOn, cmul, nadd, weight]; ring
  · simp [SideOpen]
  · simp [SideOpen]
  · simp [SideOpen]
  · simp [SideOpen]
  · intro h
    have hy := congrArg Num4.y h
    revert hy
    decide

end APFSib.NextAxisForm

/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_three_axes_from_two_gaussian_parts_the_weight_keeping_half_turns_are_the_common_knock_and_three_axes_and_the_corner_turn_is_about_the_third
title: Three axes from two Gaussian parts. The weight-keeping half turns of a way are the common knock and three
 axes; the corner turn that carries one axis to another is about the third
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 07:31: "1", to "P8 and P9 from the marks".
status: theorems on supplied definitions: Num4, qmul, weight, turnInPlace (APFPaper6), seven definition files of
 Sib's (f8b239d, f365280, b45caa3, a9b1cf7, bc59a30, f224856, 9961fba) copied byte for byte, and this packet's
 gmap, commonKnock, quarterAbout, eightRoots and conjQ. Research under record 196; no count change.
statement: in words.
 1. The common knock is the turn in place by the unit (0, 1, 0, 0), what a knock of both modulators reads as. It
    and the three half turns are maps of the two parts by Gaussian coefficients; the three half turns are
    products by the units -k, j and -i from the far side. Every map by Gaussian coefficients commutes with the
    common knock.
 2. Three axes, nothing more. A map of the two parts by Gaussian coefficients that keeps every weight, and that
    turned twice negates every number, has one of eight lists of coefficients. (Two counting lemmas carry it:
    four, or two, whole numbers whose squares sum to one.)
 3. The eight are the common knock and its reverse, and the half turns about three axes, each in two senses.
 4. The three half turns compose as the units do: each is the product of the other two, any two anticommute,
    each keeps every weight and turned twice negates; the common knock commutes with all three, so it is no axis.
 5. Keeping the weight is needed: a map by Gaussian coefficients that turned twice negates, but does not keep the
    weight, lies outside the eight.
 6. The corner. The quarter turn about an axis, turned twice, is twice the half turn about it. The quarter turn
    about each axis carries the next axis's half turn to the one after. From the third axis to the first, the
    quarter turns about the second axis, in either sense, are the only quarter turns about an axis that carry
    one to the other, with either sign.
 7. The mirror. Negating the last three parts reads a product from the other side. Read so, each of the turn
    rule's six corner multipliers, 1 plus or minus i, j or k on the near side, is the quarter turn about one of
    the three axes, in one sense or the other.
 8. The three axes from the heading turn. A knock of one ring alone, (u, v) to (i u, v), is a map by Gaussian
    coefficients that keeps every weight, undone by its reverse. The heading turn moved by it, the knock after
    the heading turn after the knock's reverse, is the first axis's half turn; and the first axis's after the
    heading turn is the third's. So the three axes are the heading turn, its image under a knock of one ring,
    and their product.
note: What it shows. Under two Gaussian parts (D0), P9's "three axes, nothing more" is a theorem, given that a
 half turn is a map by Gaussian coefficients that keeps every weight and turned twice negates. The first two hold
 of every hold of two rings under P2 (record 193; row 1031: a ring permutation and individual quarter turns), and
 the third is how the heading turn behaves (b45caa3: turned twice it negates). The three axes are the heading
 turn, its image under a knock of one ring, and their product (8). P8's "about an axis square to both" is then a
 theorem, given that a corner's turn is a quarter turn about one of those axes carrying the old axis to the new
 (6). Whether these readings are already counted is the author's. No count moves here.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_MapsOfAWaysTwoGaussianPartsTheCommonKnockTheQuarterTurnAboutAnAxisAndTheMirror
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.ThreeAxes

open APFPaper6.TurnRule3 APFSib.Exclusion APFSib.TheBand APFSib.BreakingTheBand APFSib.WorldTurned

/-- 1. The common knock and the three half turns are maps by Gaussian coefficients; every such map commutes with
the common knock. -/
theorem the_common_knock_and_the_three_half_turns_are_maps_of_the_two_parts_by_gaussian_coefficients :
    (∀ q, commonKnock q = turnInPlace ⟨0, 1, 0, 0⟩ q) ∧
      (∀ q, commonKnock q = gmap 0 1 0 0 0 0 0 1 q) ∧
      (∀ q, halfTurnX q = gmap 0 0 0 (-1) 0 (-1) 0 0 q) ∧
      (∀ q, headTurn q = gmap 0 0 (-1) 0 1 0 0 0 q) ∧
      (∀ q, otherHalfTurn q = gmap 0 (-1) 0 0 0 0 0 1 q) ∧
      (∀ q, halfTurnX q = qmul q ⟨0, 0, 0, -1⟩) ∧
      (∀ q, headTurn q = qmul q ⟨0, 0, 1, 0⟩) ∧
      (∀ q, otherHalfTurn q = qmul q ⟨0, -1, 0, 0⟩) ∧
      (∀ (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) (q : Num4),
        gmap a1 a2 b1 b2 c1 c2 d1 d2 (commonKnock q) = commonKnock (gmap a1 a2 b1 b2 c1 c2 d1 d2 q)) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_,
    fun q => ?_, fun a1 a2 b1 b2 c1 c2 d1 d2 q => ?_⟩
  · ext <;> simp only [commonKnock, turnInPlace, qmul] <;> ring
  · ext <;> simp only [commonKnock, gmap] <;> ring
  · ext <;> simp only [halfTurnX, gmap] <;> ring
  · ext <;> simp only [headTurn, gmap] <;> ring
  · ext <;> simp only [otherHalfTurn, gmap] <;> ring
  · ext <;> simp only [halfTurnX, qmul] <;> ring
  · ext <;> simp only [headTurn, qmul] <;> ring
  · ext <;> simp only [otherHalfTurn, qmul] <;> ring
  · ext <;> simp only [commonKnock, gmap] <;> ring

/-- Four whole numbers whose squares sum to one: one of them is one or minus one, the rest nought. -/
theorem four_whole_numbers_whose_squares_sum_to_one (p q r s : ℤ) (h : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 1) :
    (p, q, r, s) ∈ [(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, 0, -1, 0),
      (0, 0, 0, 1), (0, 0, 0, -1)] := by
  have key : ∀ t u : ℤ, t ^ 2 + u = 1 → 0 ≤ u → -1 ≤ t ∧ t ≤ 1 := by
    intro t u h hu
    constructor <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]
  obtain ⟨lp, up⟩ := key p (q ^ 2 + r ^ 2 + s ^ 2) (by linarith) (by positivity)
  obtain ⟨lq, uq⟩ := key q (p ^ 2 + r ^ 2 + s ^ 2) (by linarith) (by positivity)
  obtain ⟨lr, ur⟩ := key r (p ^ 2 + q ^ 2 + s ^ 2) (by linarith) (by positivity)
  obtain ⟨ls, us⟩ := key s (p ^ 2 + q ^ 2 + r ^ 2) (by linarith) (by positivity)
  clear key
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> simp_all

/-- Two whole numbers whose squares sum to one. -/
theorem two_whole_numbers_whose_squares_sum_to_one (p q : ℤ) (h : p ^ 2 + q ^ 2 = 1) :
    (p, q) ∈ [(1, 0), (-1, 0), (0, 1), (0, -1)] := by
  have hpq := four_whole_numbers_whose_squares_sum_to_one p q 0 0 (by linarith)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq ⊢
  omega

/-- 2. Three axes, nothing more: a weight-keeping map by Gaussian coefficients that turned twice negates has one of
eight lists of coefficients. -/
theorem the_weight_keeping_maps_of_the_two_parts_that_turned_twice_negate_are_eight
    (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ)
    (hw : ∀ q, weight (gmap a1 a2 b1 b2 c1 c2 d1 d2 q) = weight q)
    (hsq : ∀ q, gmap a1 a2 b1 b2 c1 c2 d1 d2 (gmap a1 a2 b1 b2 c1 c2 d1 d2 q) = neg4 q) :
    (a1, a2, b1, b2, c1, c2, d1, d2) ∈ eightRoots := by
  have e1 := hw ⟨1, 0, 0, 0⟩
  have e2 := hw ⟨0, 0, 1, 0⟩
  have e3 := hw ⟨1, 0, 1, 0⟩
  have e4 := hw ⟨1, 0, 0, 1⟩
  have s1 := hsq ⟨1, 0, 0, 0⟩
  have s2 := hsq ⟨0, 0, 1, 0⟩
  simp only [gmap, weight, neg4, Num4.mk.injEq] at e1 e2 e3 e4 s1 s2
  have h1 : a1 ^ 2 + a2 ^ 2 + c1 ^ 2 + c2 ^ 2 = 1 := by linear_combination e1
  have h2 : b1 ^ 2 + b2 ^ 2 + d1 ^ 2 + d2 ^ 2 = 1 := by linear_combination e2
  have o1 : a1 * b1 + a2 * b2 + c1 * d1 + c2 * d2 = 0 := by
    have : 2 * (a1 * b1 + a2 * b2 + c1 * d1 + c2 * d2) = 0 := by linear_combination e3 - e1 - e2
    linarith
  have o2 : a2 * b1 - a1 * b2 + c2 * d1 - c1 * d2 = 0 := by
    have : 2 * (a2 * b1 - a1 * b2 + c2 * d1 - c1 * d2) = 0 := by linear_combination e4 - e1 - e2
    linarith
  clear e1 e2 e3 e4 hw hsq
  have hac := four_whole_numbers_whose_squares_sum_to_one a1 a2 c1 c2 h1
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac
  rcases hac with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  -- a is a unit and c is nought: then b is nought and d is a unit
  · have hb1 : b1 = 0 := by linarith
    have hb2 : b2 = 0 := by linarith
    subst hb1 hb2
    have hd := two_whole_numbers_whose_squares_sum_to_one d1 d2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · have hb1 : b1 = 0 := by linarith
    have hb2 : b2 = 0 := by linarith
    subst hb1 hb2
    have hd := two_whole_numbers_whose_squares_sum_to_one d1 d2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · have hb1 : b1 = 0 := by linarith
    have hb2 : b2 = 0 := by linarith
    subst hb1 hb2
    have hd := two_whole_numbers_whose_squares_sum_to_one d1 d2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [eightRoots]
  · have hb1 : b1 = 0 := by linarith
    have hb2 : b2 = 0 := by linarith
    subst hb1 hb2
    have hd := two_whole_numbers_whose_squares_sum_to_one d1 d2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [eightRoots]
  -- a is nought and c is a unit: then d is nought and b is a unit
  · have hd1 : d1 = 0 := by linarith
    have hd2 : d2 = 0 := by linarith
    subst hd1 hd2
    have hb := two_whole_numbers_whose_squares_sum_to_one b1 b2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [eightRoots]
  · have hd1 : d1 = 0 := by linarith
    have hd2 : d2 = 0 := by linarith
    subst hd1 hd2
    have hb := two_whole_numbers_whose_squares_sum_to_one b1 b2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [eightRoots]
  · have hd1 : d1 = 0 := by linarith
    have hd2 : d2 = 0 := by linarith
    subst hd1 hd2
    have hb := two_whole_numbers_whose_squares_sum_to_one b1 b2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [eightRoots]
  · have hd1 : d1 = 0 := by linarith
    have hd2 : d2 = 0 := by linarith
    subst hd1 hd2
    have hb := two_whole_numbers_whose_squares_sum_to_one b1 b2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [eightRoots]

/-- 3. The eight are the common knock and its reverse, and the half turns about three axes in two senses. -/
theorem the_eight_are_the_common_knock_and_the_half_turns_about_three_axes :
    gmap 0 1 0 0 0 0 0 1 = commonKnock ∧ gmap 0 (-1) 0 0 0 0 0 (-1) = (fun q => neg4 (commonKnock q)) ∧
      gmap 0 0 0 (-1) 0 (-1) 0 0 = halfTurnX ∧ gmap 0 0 0 1 0 1 0 0 = (fun q => neg4 (halfTurnX q)) ∧
      gmap 0 0 (-1) 0 1 0 0 0 = headTurn ∧ gmap 0 0 1 0 (-1) 0 0 0 = headTurnBack ∧
      gmap 0 (-1) 0 0 0 0 0 1 = otherHalfTurn ∧ gmap 0 1 0 0 0 0 0 (-1) = (fun q => neg4 (otherHalfTurn q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext q <;> ext <;>
    simp only [gmap, commonKnock, halfTurnX, headTurn, headTurnBack, otherHalfTurn, neg4] <;> ring

/-- 4. The three half turns compose as the units do; the common knock commutes with all three. -/
theorem the_three_half_turns_compose_as_the_units_and_the_common_knock_is_no_axis :
    (∀ q, halfTurnX (headTurn q) = otherHalfTurn q) ∧ (∀ q, headTurn (otherHalfTurn q) = halfTurnX q) ∧
      (∀ q, otherHalfTurn (halfTurnX q) = headTurn q) ∧
      (∀ q, headTurn (halfTurnX q) = neg4 (otherHalfTurn q)) ∧
      (∀ q, otherHalfTurn (headTurn q) = neg4 (halfTurnX q)) ∧
      (∀ q, halfTurnX (otherHalfTurn q) = neg4 (headTurn q)) ∧
      (∀ q, commonKnock (halfTurnX q) = halfTurnX (commonKnock q)) ∧
      (∀ q, commonKnock (headTurn q) = headTurn (commonKnock q)) ∧
      (∀ q, commonKnock (otherHalfTurn q) = otherHalfTurn (commonKnock q)) ∧
      (∀ q, halfTurnX (halfTurnX q) = neg4 q) ∧ (∀ q, headTurn (headTurn q) = neg4 q) ∧
      (∀ q, otherHalfTurn (otherHalfTurn q) = neg4 q) ∧ (∀ q, commonKnock (commonKnock q) = neg4 q) ∧
      (∀ q, weight (halfTurnX q) = weight q) ∧ (∀ q, weight (headTurn q) = weight q) ∧
      (∀ q, weight (otherHalfTurn q) = weight q) ∧ (∀ q, weight (commonKnock q) = weight q) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_,
    fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_,
    fun q => ?_, fun q => ?_⟩
  all_goals first
    | (ext <;> simp only [halfTurnX, headTurn, otherHalfTurn, commonKnock, neg4] <;> ring)
    | (simp only [weight, halfTurnX, headTurn, otherHalfTurn, commonKnock]; ring)

/-- 5. Keeping the weight is needed. -/
theorem without_the_weight_kept_a_map_that_turned_twice_negates_can_lie_outside_the_eight :
    (∀ q, gmap 0 1 1 0 0 0 0 (-1) (gmap 0 1 1 0 0 0 0 (-1) q) = neg4 q) ∧
      weight (gmap 0 1 1 0 0 0 0 (-1) ⟨0, 0, 1, 0⟩) ≠ weight ⟨0, 0, 1, 0⟩ ∧
      ((0 : ℤ), (1 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)) ∉ eightRoots := by
  refine ⟨fun q => ?_, ?_, ?_⟩
  · ext <;> simp only [gmap, neg4] <;> ring
  · simp [gmap, weight]
  · simp [eightRoots]

/-- 6. The corner: a quarter turn twice is twice the half turn; each quarter turn carries one axis to the next;
from the third axis to the first only the second axis's quarter turns do. -/
theorem the_corner_turn_that_carries_one_axis_to_another_is_about_the_third :
    (∀ q, quarterAbout headTurn (quarterAbout headTurn q) =
        ⟨2 * (headTurn q).r, 2 * (headTurn q).x, 2 * (headTurn q).y, 2 * (headTurn q).z⟩) ∧
      (∀ q, quarterAbout halfTurnX (quarterAbout halfTurnX q) =
        ⟨2 * (halfTurnX q).r, 2 * (halfTurnX q).x, 2 * (halfTurnX q).y, 2 * (halfTurnX q).z⟩) ∧
      (∀ q, quarterAbout otherHalfTurn (quarterAbout otherHalfTurn q) =
        ⟨2 * (otherHalfTurn q).r, 2 * (otherHalfTurn q).x, 2 * (otherHalfTurn q).y, 2 * (otherHalfTurn q).z⟩) ∧
      (∀ q, quarterAbout headTurn (otherHalfTurn q) = halfTurnX (quarterAbout headTurn q)) ∧
      (∀ q, quarterAbout otherHalfTurn (halfTurnX q) = headTurn (quarterAbout otherHalfTurn q)) ∧
      (∀ q, quarterAbout halfTurnX (headTurn q) = otherHalfTurn (quarterAbout halfTurnX q)) ∧
      (∀ q, quarterAbout headTurnBack (otherHalfTurn q) = neg4 (halfTurnX (quarterAbout headTurnBack q))) ∧
      (∀ X ∈ [halfTurnX, (fun q => neg4 (halfTurnX q)), otherHalfTurn, (fun q => neg4 (otherHalfTurn q))],
        (¬ ∀ q, quarterAbout X (otherHalfTurn q) = halfTurnX (quarterAbout X q)) ∧
          (¬ ∀ q, quarterAbout X (otherHalfTurn q) = neg4 (halfTurnX (quarterAbout X q)))) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, ?_⟩
  all_goals try (ext <;> simp only [quarterAbout, halfTurnX, headTurn, headTurnBack, otherHalfTurn, neg4] <;> ring)
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    have h0 := h ⟨1, 0, 0, 0⟩ <;>
    simp [quarterAbout, halfTurnX, otherHalfTurn, neg4] at h0

/-- 7. The mirror: negating the last three parts reads a product from the other side, and each of the turn rule's
six corner multipliers on the near side reads as the quarter turn about one of the three axes. -/
theorem read_in_the_mirror_the_turn_rules_corner_multipliers_are_the_quarter_turns_about_the_three_axes :
    (∀ a b : Num4, conjQ (qmul a b) = qmul (conjQ b) (conjQ a)) ∧ (∀ q, conjQ (conjQ q) = q) ∧
      (∀ q, conjQ (qmul ⟨1, 1, 0, 0⟩ q) = quarterAbout otherHalfTurn (conjQ q)) ∧
      (∀ q, conjQ (qmul ⟨1, -1, 0, 0⟩ q) = quarterAbout (fun p => neg4 (otherHalfTurn p)) (conjQ q)) ∧
      (∀ q, conjQ (qmul ⟨1, 0, 1, 0⟩ q) = quarterAbout headTurnBack (conjQ q)) ∧
      (∀ q, conjQ (qmul ⟨1, 0, -1, 0⟩ q) = quarterAbout headTurn (conjQ q)) ∧
      (∀ q, conjQ (qmul ⟨1, 0, 0, 1⟩ q) = quarterAbout halfTurnX (conjQ q)) ∧
      (∀ q, conjQ (qmul ⟨1, 0, 0, -1⟩ q) = quarterAbout (fun p => neg4 (halfTurnX p)) (conjQ q)) := by
  refine ⟨fun a b => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_,
    fun q => ?_⟩ <;>
    ext <;> simp only [conjQ, qmul, quarterAbout, otherHalfTurn, headTurn, headTurnBack, halfTurnX, neg4] <;> ring

/-- 8. The three axes from the heading turn: moved by a knock of one ring it is the first axis's half turn, and
the product of the two is the third's. -/
theorem the_heading_turn_moved_by_a_knock_of_one_ring_is_the_first_axis_and_their_product_the_third :
    (∀ q, gmap 0 1 0 0 0 0 1 0 q = ⟨-q.x, q.r, q.y, q.z⟩) ∧
      (∀ q, weight (gmap 0 1 0 0 0 0 1 0 q) = weight q) ∧
      (∀ q, gmap 0 1 0 0 0 0 1 0 (gmap 0 (-1) 0 0 0 0 1 0 q) = q) ∧
      (∀ q, gmap 0 1 0 0 0 0 1 0 (headTurn (gmap 0 (-1) 0 0 0 0 1 0 q)) = halfTurnX q) ∧
      (∀ q, halfTurnX (headTurn q) = otherHalfTurn q) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · ext <;> simp only [gmap] <;> ring
  · simp only [gmap, weight]; ring
  · ext <;> simp only [gmap] <;> ring
  · ext <;> simp only [gmap, headTurn, halfTurnX] <;> ring
  · exact the_three_half_turns_compose_as_the_units_and_the_common_knock_is_no_axis.1 q

end APFSib.ThreeAxes

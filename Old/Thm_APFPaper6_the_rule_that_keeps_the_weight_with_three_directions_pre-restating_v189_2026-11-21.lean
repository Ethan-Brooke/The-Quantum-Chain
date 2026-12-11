/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_rule_that_keeps_the_weight_with_three_directions
title: With three directions, the turn rule with every corner reversed keeps the weight and every pair total at nine a record for every number of records, and with straight on as one a corner must be exactly minus its eighth turn or there are no corners
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TheKeptRule3; Def_APFPaper6_PairsOfWays3 (pass 63). The author's ruling of 2026-11-19
 11:32 HST (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19). The numbers were first
 found by machine (NOTE_what_was_missed_the_signs_of_the_corners_and_going_back_2026-11-19).
consumes_inputs: none.
statement: (the_kept_table3_times_its_mirror) with every corner reversed, the table times its mirror is
 nine on the diagonal and nothing off it. (one_record_of_the_kept_rule3) one record of the pair total on
 ends that count s where two ways meet and nothing elsewhere gives nine s for one start and nothing for
 two. (the_pair_total3_is_kept) for every number of records t and any two starts, the pair total with one
 at every end is nine to the t if the two starts are the same place and heading, and nothing if not.
 (the_weight3_is_nine_to_the_t, two_starts3_never_get_a_pair_number) so the weight from one start is nine
 to the t, and two different starts have no pair total at any t.
 (the_filed_corner_is_the_corner_taken_once, the_filed_rule3_does_not_keep) the rule as first filed is the
 corner taken once, and its table times its mirror is not nothing off the diagonal.
 (the_size_and_sign_of_a_corner_are_forced) with a corner's number taken r times, the table times its
 mirror is a whole number on the diagonal and nothing off it exactly when r is minus one or nothing.
 (four_corners_round_are_still_the_reverse3) four corners about one axis multiply by minus four.
 (turning_back_still_cancels3) the two ways of turning straight back about one axis carry numbers that
 total nothing. (a_corner_and_back_is_plain_and_three_round_are_reversed) a corner and its way back
 multiply by two, as before; three corners that bring a heading back multiply by (-2, -2, 0, 0), the
 reverse of what they did under the rule as first filed.
 Helpers: stepTo3_same_heading, num4_part_by_part, a_plain_number_between.
reading: with three directions going back fixes the size of a corner's number as well as its sign: a
 corner is minus (one and its axis). The weight is then carried at exactly nine a record.
not_claimed: that these are the only choices when each corner may have its own sign (found by a machine
 search of every choice, 32 of 16,777,216, all this rule relabelled; not typed); that the weight where
 ways meet is this pair total; that a way carries a number of four whole parts; that one record of the
 rule is a process that keeps no record (the author's ruling, not derived); anything about the rate, the
 waves, the stripes, or the patterns that no longer fade (not typed here).
-/
import Definitions.Def_APFPaper6_TheKeptRule3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem stepTo3_same_heading (a b : V3) (m : Heading) : stepTo3 a m = stepTo3 b m ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg V3.x h
    have h2 := congrArg V3.y h
    have h3 := congrArg V3.z h
    simp only [stepTo3] at h1 h2 h3
    cases a; cases b
    simp only [V3.mk.injEq]
    dsimp only at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h; rw [h]

theorem num4_part_by_part (p q : Num4) (hr : p.r = q.r) (hx : p.x = q.x) (hy : p.y = q.y)
    (hz : p.z = q.z) : p = q := by
  cases p; cases q; simp only [Num4.mk.injEq]; exact ⟨hr, hx, hy, hz⟩

theorem a_plain_number_between (p q : Num4) (s : ℤ) (P : Prop) [Decidable P] :
    qmul (qmul p (if P then ⟨s, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩)) q =
      if P then ⟨s * (qmul p q).r, s * (qmul p q).x, s * (qmul p q).y, s * (qmul p q).z⟩
      else ⟨0, 0, 0, 0⟩ := by
  split
  · simp only [qmul]; congr 1 <;> ring
  · simp [qmul]

theorem the_kept_table3_times_its_mirror (h g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumK h d)) (cornerNumK g d)) =
      if h = g then ⟨9, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases h <;> cases g <;> decide +kernel

theorem one_record_of_the_kept_rule3 (s : ℤ) (a b : V3) (h g : Heading) :
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumK h m))
        (if m = n ∧ stepTo3 a m = stepTo3 b n then ⟨s, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩)) (cornerNumK g n))) =
      if h = g ∧ a = b then ⟨9 * s, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  simp only [a_plain_number_between]
  have hA := the_kept_table3_times_its_mirror h g
  have hr := congrArg Num4.r hA
  have hx := congrArg Num4.x hA
  have hy := congrArg Num4.y hA
  have hz := congrArg Num4.z hA
  simp only [sum6] at hr hx hy hz
  by_cases hab : a = b
  · subst hab
    by_cases hg : h = g
    · subst hg
      simp only [if_true] at hr hx hy hz
      apply num4_part_by_part
      · simp [sum6]; linear_combination s * hr
      · simp [sum6]; linear_combination s * hx
      · simp [sum6]; linear_combination s * hy
      · simp [sum6]; linear_combination s * hz
    · simp only [if_neg hg] at hr hx hy hz
      apply num4_part_by_part
      · simp [sum6, hg]; linear_combination s * hr
      · simp [sum6, hg]; linear_combination s * hx
      · simp [sum6, hg]; linear_combination s * hy
      · simp [sum6, hg]; linear_combination s * hz
  · simp [sum6, stepTo3_same_heading, hab]

theorem the_pair_total3_is_kept (t : ℕ) : ∀ (a b : V3) (h g : Heading),
    pairTotal3K t (fun _ _ => 1) a b h g =
      if h = g ∧ a = b then ⟨(9 : ℤ) ^ t, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  induction t with
  | zero => intro a b h g; simp [pairTotal3K]
  | succ t ih =>
    intro a b h g
    simp only [pairTotal3K, ih]
    rw [one_record_of_the_kept_rule3]
    have e : (9 : ℤ) ^ (t + 1) = 9 * 9 ^ t := by ring
    rw [e]

theorem the_weight3_is_nine_to_the_t (t : ℕ) (a : V3) (h : Heading) :
    pairTotal3K t (fun _ _ => 1) a a h h = ⟨(9 : ℤ) ^ t, 0, 0, 0⟩ := by
  rw [the_pair_total3_is_kept]; simp

theorem two_starts3_never_get_a_pair_number (t : ℕ) (a b : V3) (h g : Heading)
    (hne : ¬(h = g ∧ a = b)) :
    pairTotal3K t (fun _ _ => 1) a b h g = ⟨0, 0, 0, 0⟩ := by
  rw [the_pair_total3_is_kept, if_neg hne]

theorem the_filed_corner_is_the_corner_taken_once (h b : Heading) :
    cornerNumR 1 h b = cornerNum h b := by
  cases h <;> cases b <;> decide +kernel

theorem the_filed_rule3_does_not_keep :
    gram3R 1 Heading.px Heading.py ≠ ⟨0, 0, 0, 0⟩ := by
  decide +kernel

theorem the_size_and_sign_of_a_corner_are_forced (r : ℤ) :
    (∀ h g : Heading, gram3R r h g = if h = g then ⟨1 + 8 * r ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩) ↔
      (r = -1 ∨ r = 0) := by
  constructor
  · intro hk
    have e := congrArg Num4.r (hk Heading.px Heading.py)
    simp [gram3R, sum6, cornerNumR, cornerNum, headVec, dot, cross, along, qmul, qconj] at e
    have h2 : r * (r + 1) = 0 := by nlinarith [e]
    rcases mul_eq_zero.mp h2 with h0 | h1
    · right; exact h0
    · left; linarith
  · rintro (rfl | rfl) h g <;> cases h <;> cases g <;> decide +kernel

theorem four_corners_round_are_still_the_reverse3 :
    qmul (cornerNumK Heading.my Heading.px) (qmul (cornerNumK Heading.mx Heading.my)
      (qmul (cornerNumK Heading.py Heading.mx) (cornerNumK Heading.px Heading.py))) = ⟨-4, 0, 0, 0⟩ := by
  decide +kernel

theorem turning_back_still_cancels3 :
    qmul (cornerNumK Heading.py Heading.mx) (cornerNumK Heading.px Heading.py) = ⟨0, 0, 0, 2⟩ ∧
      qmul (cornerNumK Heading.my Heading.mx) (cornerNumK Heading.px Heading.my) = ⟨0, 0, 0, -2⟩ := by
  decide +kernel

theorem a_corner_and_back_is_plain_and_three_round_are_reversed :
    qmul (cornerNumK Heading.py Heading.px) (cornerNumK Heading.px Heading.py) = ⟨2, 0, 0, 0⟩ ∧
      qmul (cornerNumK Heading.pz Heading.px) (qmul (cornerNumK Heading.py Heading.pz)
        (cornerNumK Heading.px Heading.py)) = ⟨-2, -2, 0, 0⟩ := by
  decide +kernel

end APFPaper6.TurnRule3

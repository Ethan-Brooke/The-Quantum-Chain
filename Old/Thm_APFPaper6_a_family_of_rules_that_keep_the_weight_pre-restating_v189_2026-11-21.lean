/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_family_of_rules_that_keep_the_weight
title: With three directions, a rule with straight on times s, a corner onto the next axis r1 times its eighth turn and a corner onto the axis before r2 times it keeps the weight exactly when s times (r1 and r2) and twice r1 r2 total nothing; the rules of passes 67 and 69 are the two ends
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_AxisOrderFamily; Thm_APFPaper6_the_rule_that_keeps_the_weight_with_three_directions
 (pass 67), whose helper theorems are used. The author's "look at this more carefully" of 2026-11-19
 12:06 HST. The family was found by hand in this pass and checked by machine before typing.
consumes_inputs: none.
statement: (the_family_table_times_its_mirror, with one staged theorem for each first heading) if
 s (r1 + r2) + 2 r1 r2 = 0 then the table times its mirror is s squared and four r1 squared and four r2
 squared on the diagonal, and nothing off it. (the_family_keeps_the_weight_only_so) if the table times
 its mirror has that form then s (r1 + r2) + 2 r1 r2 = 0. (one_record_of_the_family,
 the_family_keeps_the_pair_total) under that condition the pair total with one at every end is that
 whole number to the t for one start and nothing for two different starts, for every t.
 (the_two_rules_are_the_ends_of_the_family) with s one and both corners minus one the numbers are those
 of the kept rule of pass 67; with no straight on, the next axis one and the axis before nothing, they
 are those of pass 69. (a_rule_between_the_two_keeps_the_weight) with s three, the next axis three and
 the axis before minus one, the weight from one start is forty-nine to the t.
reading: going straight on is not what divides the rule of pass 67 from the rule of pass 69. There is a
 line of weight-keeping rules between them, all but one end with straight on. What sets the rule of
 pass 67 apart is that it treats the axis next and the axis before alike, which is what a quarter turn
 of the grid exchanges.
not_claimed: that any of these rules is adopted; anything about their waves, rates or errors (by machine
 only); that every weight-keeping rule on six headings is in this family (corners may carry other
 numbers than a whole multiple of the eighth turn; not looked at); that a rule the same after every
 turn of the grid must have the four patterns of pass 69 (by machine and by hand, not typed).
-/
import Definitions.Def_APFPaper6_AxisOrderFamily
import Theorems.Thm_APFPaper6_the_rule_that_keeps_the_weight_with_three_directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_family_table_times_its_mirror_from_px (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.px d)) (cornerNumF s r1 r2 g d)) =
      if Heading.px = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_mx (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.mx d)) (cornerNumF s r1 r2 g d)) =
      if Heading.mx = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_py (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.py d)) (cornerNumF s r1 r2 g d)) =
      if Heading.py = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_my (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.my d)) (cornerNumF s r1 r2 g d)) =
      if Heading.my = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_pz (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.pz d)) (cornerNumF s r1 r2 g d)) =
      if Heading.pz = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_mz (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.mz d)) (cornerNumF s r1 r2 g d)) =
      if Heading.mz = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror (s r1 r2 : ℤ) (hc : s * (r1 + r2) + 2 * r1 * r2 = 0)
    (h g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 h d)) (cornerNumF s r1 r2 g d)) =
      if h = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases h
  · exact the_family_table_times_its_mirror_from_px s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_mx s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_py s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_my s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_pz s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_mz s r1 r2 hc g

theorem the_family_keeps_the_weight_only_so (s r1 r2 : ℤ)
    (hk : ∀ h g : Heading, sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 h d)) (cornerNumF s r1 r2 g d)) =
      if h = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩) :
    s * (r1 + r2) + 2 * r1 * r2 = 0 := by
  have e := congrArg Num4.r (hk Heading.px Heading.py)
  simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] at e
  linarith [e]

theorem one_record_of_the_family (s r1 r2 : ℤ) (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (c : ℤ)
    (a b : V3) (h g : Heading) :
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumF s r1 r2 h m))
        (if m = n ∧ stepTo3 a m = stepTo3 b n then ⟨c, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩))
        (cornerNumF s r1 r2 g n))) =
      if h = g ∧ a = b then ⟨(s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) * c, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  simp only [a_plain_number_between]
  have hA := the_family_table_times_its_mirror s r1 r2 hc h g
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
      · simp [sum6]; linear_combination c * hr
      · simp [sum6]; linear_combination c * hx
      · simp [sum6]; linear_combination c * hy
      · simp [sum6]; linear_combination c * hz
    · simp only [if_neg hg] at hr hx hy hz
      apply num4_part_by_part
      · simp [sum6, hg]; linear_combination c * hr
      · simp [sum6, hg]; linear_combination c * hx
      · simp [sum6, hg]; linear_combination c * hy
      · simp [sum6, hg]; linear_combination c * hz
  · simp [sum6, stepTo3_same_heading, hab]

theorem the_family_keeps_the_pair_total (s r1 r2 : ℤ) (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (t : ℕ) :
    ∀ (a b : V3) (h g : Heading),
      pairTotal3F s r1 r2 t (fun _ _ => 1) a b h g =
        if h = g ∧ a = b then ⟨(s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) ^ t, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  induction t with
  | zero => intro a b h g; simp [pairTotal3F]
  | succ t ih =>
    intro a b h g
    simp only [pairTotal3F, ih]
    rw [one_record_of_the_family s r1 r2 hc]
    have e : (s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) ^ (t + 1) =
        (s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) * (s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) ^ t := by ring
    rw [e]

theorem the_two_rules_are_the_ends_of_the_family (h b : Heading) :
    cornerNumF 1 (-1) (-1) h b = cornerNumK h b ∧ cornerNumF 0 1 0 h b = cornerNumN h b := by
  cases h <;> cases b <;> decide +kernel

theorem a_rule_between_the_two_keeps_the_weight (t : ℕ) (a : V3) (h : Heading) :
    pairTotal3F 3 3 (-1) t (fun _ _ => 1) a a h h = ⟨(49 : ℤ) ^ t, 0, 0, 0⟩ := by
  rw [the_family_keeps_the_pair_total 3 3 (-1) (by norm_num)]; simp

end APFPaper6.TurnRule3

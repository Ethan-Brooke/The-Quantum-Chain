/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_way_that_never_goes_straight_on_keeps_the_weight
title: A turn rule in which a way never goes straight on keeps the weight at four a record for every number of records, with the corner numbers of passes 60 and 61 as first filed: a corner every record with two directions, a corner onto the next axis in turn with three
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_CornerEveryRecord; Thm_APFPaper6_the_rule_that_keeps_the_weight and its companion
 with three directions (pass 67), whose helper theorems are used. The author's "proceed" of 2026-11-19
 11:53 HST. The rule was found in this pass while asking what the four patterns that no longer fade are.
consumes_inputs: none.
statement: Two directions. (a_corner_every_record_keeps_the_pair_total) when a way takes a corner at
 every record, left times (1, 1) or right times (1, -1), the pair total with one at every end is four to
 the t for one start and nothing for two different starts, for every t.
 (a_corner_every_record_table_keeps_every_pair_number) one record of it multiplies the pair number of any
 two patterns at a place by four. (the_table_of_pass_60_is_that_and_straight_on) the table of pass 60 is
 this table and the pattern itself. Three directions. (the_next_axis_table_times_its_mirror) when a way
 takes a corner onto the next axis in turn, with the corner numbers of pass 61, the table times its
 mirror is four on the diagonal and nothing off it. (one_record_onto_the_next_axis,
 a_corner_onto_the_next_axis_keeps_the_pair_total) so the pair total is four to the t for one start and
 nothing for two different starts, for every t. (any_corner_and_never_straight_on_does_not_keep) if a
 way may take any of the four corners and never goes straight on, the table times its mirror is not
 nothing between two headings a corner apart.
reading: the weight can be kept in two ways. If a way may go straight on, the corners must be reversed
 (pass 67) and with three directions four of six patterns at a place stay that are not round. If a way
 never goes straight on and, with three directions, turns onto the next axis in turn, the corners are as
 first filed and the weight is kept as well. By hand and by machine, not typed: in that rule only the
 two headings of one axis are in play at a record, the table between them is a two-by-two one, and three
 records are a table on a place's two-part number.
not_claimed: that either rule is adopted beyond the ruling of 11:32 HST, which was given for the rule
 with straight on; that this rule is the automaton of Bialynicki-Birula (this seat's identification, by
 hand, from excerpts of the literature); the rate, the waves or the stripes under it (by machine only: a
 third of a hop a record for long waves, with an error of the first order in the wave number); that the
 order of the axes is given by anything.
-/
import Definitions.Def_APFPaper6_CornerEveryRecord
import Theorems.Thm_APFPaper6_the_rule_that_keeps_the_weight
import Theorems.Thm_APFPaper6_the_rule_that_keeps_the_weight_with_three_directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem a_corner_every_record_keeps_the_pair_total (t : ℕ) : ∀ (a b : ℤ × ℤ) (h g : Dir4),
    pairTotalC t (fun _ _ => 1) a b h g = if h = g ∧ a = b then ((4 : ℤ) ^ t, 0) else (0, 0) := by
  induction t with
  | zero => intro a b h g; simp [pairTotalC]
  | succ t ih =>
    intro a b h g
    simp only [pairTotalC, ih]
    by_cases hab : a = b
    · subst hab
      cases h <;> cases g <;>
        simp [sum2, moveDir, moveNum, gmul, gconj, pow_succ] <;> ring
    · cases h <;> cases g <;>
        simp [sum2, moveDir, moveNum, gmul, gconj, stepTo_same_heading, hab]

theorem a_corner_every_record_table_keeps_every_pair_number (x y : Headings) :
    hpair (tableStepC x) (tableStepC y) = (4 * (hpair x y).1, 4 * (hpair x y).2) := by
  simp only [hpair, tableStepC, gmul, gconj]
  apply Prod.ext <;> dsimp only <;> ring

theorem the_table_of_pass_60_is_that_and_straight_on (x : Headings) :
    tableStep (1, 1) x = hadd x (tableStepC x) := by
  ext <;> simp [tableStep, tableStepC, hadd, gmul] <;> ring

end APFPaper6.TurnRule

namespace APFPaper6.TurnRule3

theorem the_next_axis_table_times_its_mirror (h g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumN h d)) (cornerNumN g d)) =
      if h = g then ⟨4, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases h <;> cases g <;> decide +kernel

theorem one_record_onto_the_next_axis (s : ℤ) (a b : V3) (h g : Heading) :
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumN h m))
        (if m = n ∧ stepTo3 a m = stepTo3 b n then ⟨s, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩)) (cornerNumN g n))) =
      if h = g ∧ a = b then ⟨4 * s, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  simp only [a_plain_number_between]
  have hA := the_next_axis_table_times_its_mirror h g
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

theorem a_corner_onto_the_next_axis_keeps_the_pair_total (t : ℕ) : ∀ (a b : V3) (h g : Heading),
    pairTotal3N t (fun _ _ => 1) a b h g =
      if h = g ∧ a = b then ⟨(4 : ℤ) ^ t, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  induction t with
  | zero => intro a b h g; simp [pairTotal3N]
  | succ t ih =>
    intro a b h g
    simp only [pairTotal3N, ih]
    rw [one_record_onto_the_next_axis]
    have e : (4 : ℤ) ^ (t + 1) = 4 * 4 ^ t := by ring
    rw [e]

theorem any_corner_and_never_straight_on_does_not_keep :
    sum6 (fun d => qmul (qconj (if dot (headVec Heading.px) (headVec d) = 0 then cornerNum Heading.px d
        else ⟨0, 0, 0, 0⟩)) (if dot (headVec Heading.py) (headVec d) = 0 then cornerNum Heading.py d
        else ⟨0, 0, 0, 0⟩)) ≠ ⟨0, 0, 0, 0⟩ := by
  decide +kernel

end APFPaper6.TurnRule3

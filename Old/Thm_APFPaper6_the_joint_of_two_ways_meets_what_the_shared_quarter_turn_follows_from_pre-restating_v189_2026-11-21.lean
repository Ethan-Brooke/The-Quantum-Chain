/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_joint_of_two_ways_meets_what_the_shared_quarter_turn_follows_from
title: The joint of two ways in the grid world meets the three things the shared quarter turn follows from: operations on the two ways commute, every joint is built from one joint by them, and after both ways gain a side what is left is one two-part number; so nothing goes with every operation on either way but a common multiple
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in
 Thm_APFPaper5_K4_one_shared_quarter_turn_from_one_number_after_both_gain_a_side, whose three
 hypotheses these theorems meet in whole numbers. This seat's passes 87 to 89 for two ways.
status: PROVED of the joint of pass 87. That joint was SUPPLIED; the author's yes of 2026-11-20 00:55
 HST rules the form it has. These theorems do not derive the joint: they show the conditions of the
 general theorem are not empty. No declared input is consumed.
consumes_inputs: none.
statement:
 - (the_quarter_turn_of_either_way_is_an_operation_and_is_the_quarter_turn_of_the_joint,
   a_gain_by_either_way_is_an_operation_on_that_way) the turn and the gain as operations.
 - (every_joint_is_built_from_one_joint_by_operations_on_the_two_ways) generating, from one joint.
 - (after_both_ways_gain_a_side_what_is_left_is_one_two_part_number) the third condition.
 - (a_common_multiple_goes_with_every_operation_on_either_way,
   nothing_goes_with_every_operation_on_either_way_but_a_common_multiple) one sector.
 - (a_quarter_turn_that_goes_with_every_operation_on_either_way_is_the_joints_or_its_opposite) there
   is no room in this joint for a second quarter turn.
not claimed: that two things at a place must hold this joint; anything of a joint with no shared
 quarter turn; how often. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFPaper6_what_bears_on_the_joint_of_two_ways
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-- The quarter turn of either way is an operation on that way, and it is the quarter turn of the
joint. -/
theorem the_quarter_turn_of_either_way_is_an_operation_and_is_the_quarter_turn_of_the_joint
    (J : Joint2) :
    actFirst ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ J = jquarter J ∧
      actSecond ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ J = jquarter J := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [actFirst, actSecond, opOn, cmul, nadd, jquarter, quarter] <;> ring

/-- A gain by either way is an operation on that way. -/
theorem a_gain_by_either_way_is_an_operation_on_that_way (J : Joint2) :
    gainFirst true J = actFirst ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ J ∧
      gainSecond true J = actSecond ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ J := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [gainFirst, gainSecond, actFirst, actSecond, opOn, cmul, nadd, MarkWorld.partOn] <;>
    ring

/-- Every joint is built from one joint by operations on the two ways, and adding. -/
theorem every_joint_is_built_from_one_joint_by_operations_on_the_two_ways (J : Joint2) :
    J = jadd
      (jadd
        (actFirst ⟨J.1.r, J.1.x, 0, 0⟩ ⟨0, 0, 0, 0⟩
          (actSecond ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2)))
        (actFirst ⟨J.1.y, J.1.z, 0, 0⟩ ⟨0, 0, 0, 0⟩
          (actSecond ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2))))
      (jadd
        (actFirst ⟨0, 0, J.2.r, J.2.x⟩ ⟨0, 0, 0, 0⟩
          (actSecond ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2)))
        (actFirst ⟨0, 0, J.2.y, J.2.z⟩ ⟨0, 0, 0, 0⟩
          (actSecond ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2)))) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, actFirst, actSecond, opOn, cmul, nadd] <;> ring

/-- After both ways gain a side, what is left is one two-part number: a multiple of one joint. -/
theorem after_both_ways_gain_a_side_what_is_left_is_one_two_part_number (J : Joint2) :
    gainSecond true (gainFirst true J) =
      jcmul J.1.r J.1.x ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [gainSecond, gainFirst, jcmul, cmul, MarkWorld.partOn] <;> ring

/-- A common multiple goes with adding and with every operation on either way. -/
theorem a_common_multiple_goes_with_every_operation_on_either_way (c1 c2 : ℤ) (A B : Num4)
    (J K : Joint2) :
    jcmul c1 c2 (jadd J K) = jadd (jcmul c1 c2 J) (jcmul c1 c2 K) ∧
      jcmul c1 c2 (actFirst A B J) = actFirst A B (jcmul c1 c2 J) ∧
      jcmul c1 c2 (actSecond A B J) = actSecond A B (jcmul c1 c2 J) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [jcmul, jadd, actFirst, actSecond, opOn, cmul, nadd] <;> ring

/-- Nothing goes with adding and with every operation on either way but a common multiple. -/
theorem nothing_goes_with_every_operation_on_either_way_but_a_common_multiple
    (G : Joint2 → Joint2) (hadd : ∀ J K : Joint2, G (jadd J K) = jadd (G J) (G K))
    (h1 : ∀ (A B : Num4) (J : Joint2), G (actFirst A B J) = actFirst A B (G J))
    (h2 : ∀ (A B : Num4) (J : Joint2), G (actSecond A B J) = actSecond A B (G J)) :
    ∃ c1 c2 : ℤ, ∀ J : Joint2, G J = jcmul c1 c2 J := by
  have he : ∃ c1 c2 : ℤ, G ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2) =
      jcmul c1 c2 ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2) := by
    have k1 := h1 ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2)
    have k2 := h2 ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2)
    have e1 : actFirst ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2) =
        (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
      refine Prod.ext ?_ ?_ <;> ext <;> simp [actFirst, cmul, nadd]
    have e2 : actSecond ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2) =
        (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
      refine Prod.ext ?_ ?_ <;> ext <;> simp [actSecond, opOn, cmul, nadd]
    rw [e1] at k1
    rw [e2] at k2
    generalize G ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2) = g at k1 k2 ⊢
    have a1 : g.2.r = 0 * g.1.r - 0 * g.1.x + (0 * g.2.r - 0 * g.2.x) :=
      congrArg (fun K : Joint2 => K.2.r) k1
    have a2 : g.2.x = 0 * g.1.x + 0 * g.1.r + (0 * g.2.x + 0 * g.2.r) :=
      congrArg (fun K : Joint2 => K.2.x) k1
    have a3 : g.2.y = 0 * g.1.y - 0 * g.1.z + (0 * g.2.y - 0 * g.2.z) :=
      congrArg (fun K : Joint2 => K.2.y) k1
    have a4 : g.2.z = 0 * g.1.z + 0 * g.1.y + (0 * g.2.z + 0 * g.2.y) :=
      congrArg (fun K : Joint2 => K.2.z) k1
    have b3 : g.1.y = g.1.r * 0 - g.1.x * 0 + (g.1.y * 0 - g.1.z * 0) :=
      congrArg (fun K : Joint2 => K.1.y) k2
    have b4 : g.1.z = g.1.r * 0 + g.1.x * 0 + (g.1.y * 0 + g.1.z * 0) :=
      congrArg (fun K : Joint2 => K.1.z) k2
    refine ⟨g.1.r, g.1.x, ?_⟩
    refine Prod.ext (Num4.ext ?_ ?_ ?_ ?_) (Num4.ext ?_ ?_ ?_ ?_) <;> simp only [jcmul, cmul] <;>
      omega
  obtain ⟨c1, c2, he⟩ := he
  refine ⟨c1, c2, fun J => ?_⟩
  have step := congrArg G (every_joint_is_built_from_one_joint_by_operations_on_the_two_ways J)
  rw [step]
  simp only [hadd, h1, h2, he]
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [jadd, actFirst, actSecond, opOn, cmul, nadd, jcmul] <;> ring

/-- So a quarter turn that goes with every operation on either way is the quarter turn of the joint,
or its opposite: this joint has no room for a second quarter turn. -/
theorem a_quarter_turn_that_goes_with_every_operation_on_either_way_is_the_joints_or_its_opposite
    (G : Joint2 → Joint2) (hadd : ∀ J K : Joint2, G (jadd J K) = jadd (G J) (G K))
    (h1 : ∀ (A B : Num4) (J : Joint2), G (actFirst A B J) = actFirst A B (G J))
    (h2 : ∀ (A B : Num4) (J : Joint2), G (actSecond A B J) = actSecond A B (G J))
    (hsq : ∀ J : Joint2, G (G J) = jcmul (-1) 0 J) :
    (∀ J : Joint2, G J = jquarter J) ∨ (∀ J : Joint2, G J = jcmul 0 (-1) J) := by
  obtain ⟨c1, c2, hG⟩ :=
    nothing_goes_with_every_operation_on_either_way_but_a_common_multiple G hadd h1 h2
  have k := hsq ((⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : Joint2)
  rw [hG, hG] at k
  have a' : c1 * c1 - c2 * c2 = -1 := by
    have t : c1 * (c1 * 1 - c2 * 0) - c2 * (c1 * 0 + c2 * 1) = -1 * 1 - 0 * 0 :=
      congrArg (fun K : Joint2 => K.1.r) k
    calc c1 * c1 - c2 * c2 = c1 * (c1 * 1 - c2 * 0) - c2 * (c1 * 0 + c2 * 1) := by ring
      _ = -1 * 1 - 0 * 0 := t
      _ = -1 := by norm_num
  have b' : c1 * c2 + c1 * c2 = 0 := by
    have t : c1 * (c1 * 0 + c2 * 1) + c2 * (c1 * 1 - c2 * 0) = -1 * 0 + 0 * 1 :=
      congrArg (fun K : Joint2 => K.1.x) k
    calc c1 * c2 + c1 * c2 = c1 * (c1 * 0 + c2 * 1) + c2 * (c1 * 1 - c2 * 0) := by ring
      _ = -1 * 0 + 0 * 1 := t
      _ = 0 := by norm_num
  have hc1 : c1 = 0 := by
    have hab : c1 * c2 = 0 := by linarith
    rcases mul_eq_zero.mp hab with h | h
    · exact h
    · exfalso
      rw [h] at a'
      linarith [mul_self_nonneg c1]
  have hcc : c2 * c2 = 1 := by
    rw [hc1] at a'
    linarith
  have hb : (c2 - 1) * (c2 + 1) = 0 := by
    calc (c2 - 1) * (c2 + 1) = c2 * c2 - 1 := by ring
      _ = 0 := by rw [hcc]; ring
  rcases mul_eq_zero.mp hb with h | h
  · left
    intro J
    have h1' : c2 = 1 := by linarith
    rw [hG J, hc1, h1']
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [jcmul, cmul, jquarter, quarter] <;> ring
  · right
    intro J
    have h1' : c2 = -1 := by linarith
    rw [hG J, hc1, h1']

end APFPaper6.TwoWays

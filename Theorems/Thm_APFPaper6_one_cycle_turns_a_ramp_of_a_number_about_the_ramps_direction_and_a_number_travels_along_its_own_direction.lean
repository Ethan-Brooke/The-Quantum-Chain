/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_one_cycle_turns_a_ramp_of_a_number_about_the_ramps_direction_and_a_number_travels_along_its_own_direction
title: One cycle takes a ramp of any number along any direction to sixty-four times the ramp less twice the number turned about that direction; a number turned about its own direction is itself times its weight, so a ramp along a number's own direction is moved two hops along it; a wave to first order has its number turned in place about the wave's direction; and a number's own direction is the K layer's mark
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 19:55 HST: "Yes", to this seat's question "Shall I type the long-wave
 match next: that to first order in the wave number, one cycle turns the two-part number about the
 wave's direction?" A direction; no ruling. Def_APFPaper6_ARampOfANumber (this pass), SUPPLIED. The
 theorem file of pass 139 (the model is the rule on file). Def_APFPaper6_PlaceAsCarrier (pass 81),
 whose dirOf reads a direction of the grid in the K layer's mark space. Def_APFPaper6_LongWaves3
 (pass 65), whose waveDir3 is the direction of a two-part number on file. The machine runs of pass
 141, which this types for ramps.
consumes_inputs: none.
statement: (a_record_of_a_ramp_with_a_level_part) one record of the model along an axis takes a
 whole number times a ramp with a number added to twice that, with the added number less the ramp
 direction's part along the axis times sideOf of the axis. (one_cycle_of_a_ramp) so one cycle takes
 a ramp of q along n to sixty-four times: the ramp, less twice q turned about n.
 (a_pattern_times_four_loses_nothing, one_cycle_on_file_of_a_ramp) for the rule on file: one cycle
 takes that ramp laid on the first axis to sixteen times the same, laid on the first axis.
 (a_number_turned_about_its_own_direction_is_itself_times_its_weight) q turned about ownDir q is
 weightOf q times q. (the_own_direction_has_the_weight_for_its_length) ownDir q has length
 weightOf q. (one_cycle_moves_a_ramp_along_the_numbers_own_direction) one cycle takes a ramp of q
 along ownDir q to sixty-four times the same ramp with its level lower by twice the weight: the
 ramp two hops further along ownDir q. (one_cycle_moves_a_ramp_against_the_numbers_own_direction_the_same_way)
 a ramp of q rising the other way has its level raised by twice the weight: again two hops further
 along ownDir q. (the_own_direction_read_in_the_K_layer_is_the_mark) ownDir q, read in the K layer's
 mark space as pass 81 reads a direction of the grid, is the mark of the held state pass 133 reads
 q as. (the_own_direction_is_a_quarter_of_the_direction_on_file) four times ownDir q is the
 direction waveDir3 of the two-part number q is on the first axis.
 (one_cycle_of_a_wave_to_first_order) one cycle takes the first-order wave of q with wave number n
 to sixty-four times: the first-order wave of q turned in place by the number with parts 1, -2 n,
 plus secondOrderPart. (the_part_left_over_has_the_wave_number_twice) secondOrderPart of c times n
 is c times c times secondOrderPart of n.
reading: for long waves one cycle turns the two-part number about the direction of the wave, by an
 amount that goes as the wave number. A number whose own direction is the wave's goes along it; so
 the direction a two-part number travels in is the direction of its mark. This is the form of a
 massless spin-half wave of one hand, to first order.
not_claimed: anything past first order; the part left over is written out and not bounded. That a
 wave of every wave number exists in whole numbers. That the identities for whole numbers are the
 statement for a small wave number: they are identities of polynomials, and reading them so is by
 hand. Mass. A chance. Born. Nothing here is derived from the inputs.
-/
import Definitions.Def_APFPaper6_ARampOfANumber
import Theorems.Thm_APFPaper6_the_model_of_the_rule_is_the_rule_on_file_with_a_doubling_at_each_record_straight_on

set_option autoImplicit false
namespace APFPaper6.TurnRule3
open APFPaper5.K3

theorem a_record_of_a_ramp_with_a_level_part (a : ℕ) (s β : ℤ) (n : V3) (q c : Num4) :
    recordF a (rampPlus s β n q c) =
      rampPlus (2 * s) β n q (numMinus c (nscale (axisPart a n) (sideOf a q))) := by
  funext x
  rcases a with _ | _ | a <;>
    (ext <;>
      simp only [recordF, rampPlus, hopBack, hopOn, axisPart, numPlus, numMinus, nscale, sideOf,
        qmul, dot] <;>
      ring)

theorem one_cycle_of_a_ramp (β : ℤ) (n : V3) (q : Num4) :
    runF [1, 2, 2, 1, 0, 0] (rampOf β n q) =
      fun x => nscale 64 (numMinus (rampOf β n q x) (nscale 2 (aboutDir n q))) := by
  have h0 : rampOf β n q = rampPlus 1 β n q ⟨0, 0, 0, 0⟩ := by
    funext x
    ext <;> simp only [rampOf, rampPlus, numPlus, nscale] <;> ring
  rw [h0]
  simp only [runF, a_record_of_a_ramp_with_a_level_part]
  funext x
  ext <;>
    simp only [rampPlus, axisPart, aboutDir, numPlus, numMinus, nscale, sideOf, axisUnit, qmul,
      dot] <;>
    ring

theorem a_pattern_times_four_loses_nothing (A B : Headings6) (h : h6scale 4 A = h6scale 4 B) :
    A = B := by
  simp only [h6scale, nscale, Headings6.mk.injEq, Num4.mk.injEq] at h
  ext <;> omega

theorem one_cycle_on_file_of_a_ramp (β : ℤ) (n : V3) (q : Num4) (x : V3) :
    cycleOnFile (laidOnAll 0 (rampOf β n q)) x =
      h6scale 16 (laidOn 0 (numMinus (rampOf β n q x) (nscale 2 (aboutDir n q)))) := by
  have h := congrFun (four_times_one_cycle_on_file_is_one_cycle_of_the_model (rampOf β n q)) x
  rw [one_cycle_of_a_ramp] at h
  apply a_pattern_times_four_loses_nothing
  refine h.trans ?_
  simp only [laidOnAll]
  generalize numMinus (rampOf β n q x) (nscale 2 (aboutDir n q)) = v
  ext <;>
    simp only [laidOn, h6scale, nscale, numPlus, numMinus, sideOf, axisUnit, qmul] <;>
    ring

theorem a_number_turned_about_its_own_direction_is_itself_times_its_weight (q : Num4) :
    aboutDir (ownDir q) q = nscale (weightOf q) q := by
  ext <;> simp only [aboutDir, ownDir, weightOf, numPlus, nscale, sideOf, axisUnit, qmul] <;> ring

theorem the_own_direction_has_the_weight_for_its_length (q : Num4) :
    dot (ownDir q) (ownDir q) = weightOf q ^ 2 := by
  simp only [dot, ownDir, weightOf]
  ring

theorem one_cycle_moves_a_ramp_along_the_numbers_own_direction (β : ℤ) (q : Num4) :
    runF [1, 2, 2, 1, 0, 0] (rampOf β (ownDir q) q) =
      fun x => nscale 64 (rampOf (β - 2 * weightOf q) (ownDir q) q x) := by
  rw [one_cycle_of_a_ramp, a_number_turned_about_its_own_direction_is_itself_times_its_weight]
  funext x
  ext <;> simp only [rampOf, numMinus, nscale] <;> ring

theorem one_cycle_moves_a_ramp_against_the_numbers_own_direction_the_same_way (β : ℤ) (q : Num4) :
    runF [1, 2, 2, 1, 0, 0] (rampOf β ⟨-(ownDir q).x, -(ownDir q).y, -(ownDir q).z⟩ q) =
      fun x => nscale 64
        (rampOf (β + 2 * weightOf q) ⟨-(ownDir q).x, -(ownDir q).y, -(ownDir q).z⟩ q x) := by
  rw [one_cycle_of_a_ramp]
  funext x
  ext <;>
    simp only [rampOf, aboutDir, ownDir, weightOf, numPlus, numMinus, nscale, sideOf, axisUnit,
      qmul, dot] <;>
    ring

theorem the_own_direction_read_in_the_K_layer_is_the_mark (q : Num4) :
    dirOf (ownDir q) = markDirection (heldOfNum q) := by
  ext <;>
    simp only [dirOf, ownDir, markDirection, heldOfNum, heldOf, crossRe, crossIm, recA, recB] <;>
    push_cast <;>
    ring

theorem the_own_direction_is_a_quarter_of_the_direction_on_file (q : Num4) :
    waveDir3 (2 * q.r) (2 * q.x) (2 * q.y) (-(2 * q.z)) =
      ⟨4 * (ownDir q).x, 4 * (ownDir q).y, 4 * (ownDir q).z⟩ := by
  ext <;> simp only [waveDir3, ownDir] <;> ring

theorem one_cycle_of_a_wave_to_first_order (n : V3) (q : Num4) :
    runF [1, 2, 2, 1, 0, 0] (firstOrderWave n q) = fun x =>
      nscale 64
        (numPlus
          (firstOrderWave n (turnInPlace ⟨1, -(2 * n.x), -(2 * n.y), -(2 * n.z)⟩ q) x)
          (secondOrderPart n q x)) := by
  have h0 : firstOrderWave n q = rampPlus 1 0 n (qmul q ⟨0, 1, 0, 0⟩) q := by
    funext x
    ext <;> simp only [firstOrderWave, rampPlus, numPlus, nscale] <;> ring
  rw [h0]
  simp only [runF, a_record_of_a_ramp_with_a_level_part]
  funext x
  ext <;>
    simp only [rampPlus, firstOrderWave, secondOrderPart, turnInPlace, axisPart, numPlus, numMinus,
      nscale, sideOf, axisUnit, qmul, dot] <;>
    ring

theorem the_part_left_over_has_the_wave_number_twice (c : ℤ) (n : V3) (q : Num4) (x : V3) :
    secondOrderPart ⟨c * n.x, c * n.y, c * n.z⟩ q x = nscale (c * c) (secondOrderPart n q x) := by
  ext <;> simp only [secondOrderPart, nscale, qmul, dot] <;> ring

end APFPaper6.TurnRule3

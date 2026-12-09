/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper6_on_a_wave_with_real_parts_one_cycle_of_the_rule_turns_one_part_against_the_other_by_the_wave_taken_four_hops_up_to_a_common_turn
title: With parts in any commutative ring one cycle of the rule carries the two headings' parts of a pattern along the first axis two hops apart; so on a wave with real parts one cycle, read in the K layer, is a turn of component B against component A by the wave's turn over four hops, after a common turn, sixty-four times over
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 20:14 Pacific time: "Let’s get these all fixed then move on". A
 direction. No ruling. Pass 143's theorems on whole numbers, carried to parts in a ring as pass 159 does;
 Def_APFPaper6_TheRulesCycleOnAPatternAlongTheFirstAxisWithPartsInAnyRing (this pass).
status: Ordinary algebra on SUPPLIED definitions. No declared input is used. A wave is a pattern along the
 first axis in which each hop on turns both components by one unit turn (c, s); a wave of real cosines and
 sines meets that. That (c, s) taken four times is the turn by four times the one-hop angle, so 8 pi / L
 for the longest wave on a ring of L places, needs the real cosine, which this seat's build does not
 have; it is the one step left, and it is trigonometry only.
statement: in words.
 1. With parts in any commutative ring, a record along the second axis or the third doubles a pattern
    along the first.
 2. A record along the first axis gives, at each place, the forward part of the number one hop back plus
    the backward part of the number one hop on.
 3. So one cycle of the rule gives thirty-two times the forward part of the number two hops back plus the
    backward part of the number two hops on.
 4. With real parts, read in the K layer, the forward part is twice component A with nothing for B, and
    the backward part twice component B with nothing for A.
 5. On a wave whose turn over two hops is (c, s), one cycle read in the K layer is sixty-four times
    component A turned back by (c, s) and component B turned on by it.
 6. Where c c + s s = 1, that is sixty-four times a turn of component B against component A by (c, s) taken
    twice, after a common turn back by (c, s).
 7. Where the two-hop turn is the one-hop turn (c, s) taken twice, the turn of B against A is (c, s) taken
    four times; and it is a unit turn when (c, s) is.
 8. Two common turns in a row are one; a unit common turn is undone by the turn back. So on a wave in which
    each hop on turns both components by a unit turn (c, s), one cycle read in the K layer is sixty-four
    times a turn of B against A by (c, s) taken four times, after a common turn.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper6_TheRulesCycleOnAPatternAlongTheFirstAxisWithPartsInAnyRing
import Theorems.Thm_APFPaper6_turns_made_by_running_the_rule_meet_the_second_and_third_parts_of_the_continuity_clause
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3 APFPaper5.K3

section ring
variable {K : Type*} [CommRing K]

/-- 1a. A record along the second axis doubles a pattern along the first. -/
theorem a_record_along_the_second_axis_doubles_a_pattern_along_the_first_in_any_ring (F : ℤ → NumK K) :
    recordK 1 (alongFirstK F) = alongFirstK (fun t => nscaleK 2 (F t)) := by
  funext x
  ext <;> simp only [recordK, alongFirstK, hopBack, hopOn, plusK, minusK, sideK, unitK, qmulK, nscaleK] <;>
    ring

/-- 1b. A record along the third axis doubles a pattern along the first. -/
theorem a_record_along_the_third_axis_doubles_a_pattern_along_the_first_in_any_ring (F : ℤ → NumK K) :
    recordK 2 (alongFirstK F) = alongFirstK (fun t => nscaleK 2 (F t)) := by
  funext x
  ext <;> simp only [recordK, alongFirstK, hopBack, hopOn, plusK, minusK, sideK, unitK, qmulK, nscaleK] <;>
    ring

/-- 2. A record along the first axis carries the two parts apart. -/
theorem a_record_along_the_first_axis_carries_the_two_parts_apart_in_any_ring (F : ℤ → NumK K) :
    recordK 0 (alongFirstK F) =
      alongFirstK (fun t => plusK (forwardPartK (F (t - 1))) (backwardPartK (F (t + 1)))) := by
  funext x
  rfl

/-- 3. One cycle carries the two parts two hops apart, thirty-two times over. -/
theorem one_cycle_carries_the_two_parts_two_hops_apart_in_any_ring (F : ℤ → NumK K) (x : TurnRule3.V3) :
    runK [1, 2, 2, 1, 0, 0] (alongFirstK F) x =
      nscaleK 32 (plusK (forwardPartK (F (x.x - 2))) (backwardPartK (F (x.x + 2)))) := by
  have e1 : x.x - 1 - 1 = x.x - 2 := by ring
  have e2 : x.x + 1 + 1 = x.x + 2 := by ring
  have e3 : x.x - 1 + 1 = x.x := by ring
  simp only [runK, a_record_along_the_second_axis_doubles_a_pattern_along_the_first_in_any_ring,
    a_record_along_the_third_axis_doubles_a_pattern_along_the_first_in_any_ring,
    a_record_along_the_first_axis_carries_the_two_parts_apart_in_any_ring, alongFirstK, e1, e2, e3]
  ext <;>
    simp only [forwardPartK, backwardPartK, plusK, minusK, nscaleK, sideK, unitK, qmulK] <;>
    ring

end ring

/-- 4. With real parts, read in the K layer, the forward part is twice component A and the backward part
twice component B. -/
theorem the_two_parts_read_in_the_K_layer_with_real_parts (q : NumK ℝ) :
    heldOfK (forwardPartK q) = ⟨2 * (heldOfK q).a1, 2 * (heldOfK q).a2, 0, 0⟩ ∧
      heldOfK (backwardPartK q) = ⟨0, 0, 2 * (heldOfK q).b1, 2 * (heldOfK q).b2⟩ := by
  constructor <;> ext <;>
    simp only [heldOfK, forwardPartK, backwardPartK, plusK, minusK, sideK, unitK, qmulK] <;> ring

/-- 5. On a wave whose turn over two hops is (c, s), one cycle read in the K layer is sixty-four times
component A turned back by (c, s) and component B turned on by it. -/
theorem on_a_wave_one_cycle_carries_the_components_apart_by_the_two_hop_turn (F : ℤ → NumK ℝ) (x : TurnRule3.V3)
    (c s : ℝ)
    (hb : heldOfK (F (x.x - 2)) = commonTurn c (-s) (heldOfK (F x.x)))
    (hf : heldOfK (F (x.x + 2)) = commonTurn c s (heldOfK (F x.x))) :
    heldOfK (runK [1, 2, 2, 1, 0, 0] (alongFirstK F) x) =
      scaleHeld 64 (partsCarriedApart c s (heldOfK (F x.x))) := by
  rw [one_cycle_carries_the_two_parts_two_hops_apart_in_any_ring]
  have b1 := congrArg Held2.a1 hb
  have b2 := congrArg Held2.a2 hb
  have f1 := congrArg Held2.b1 hf
  have f2 := congrArg Held2.b2 hf
  simp only [heldOfK, commonTurn] at b1 b2 f1 f2
  ext <;>
    simp only [heldOfK, scaleHeld, partsCarriedApart, nscaleK, plusK, minusK, forwardPartK,
      backwardPartK, sideK, unitK, qmulK]
  · linear_combination 64 * b1
  · linear_combination 64 * b2
  · linear_combination 64 * f1
  · linear_combination 64 * f2

/-- 6. Where c c + s s = 1, that is sixty-four times a turn of component B against component A by (c, s)
taken twice, after a common turn back by (c, s). -/
theorem on_a_wave_one_cycle_is_a_turn_of_one_component_against_the_other_after_a_common_turn
    (F : ℤ → NumK ℝ) (x : TurnRule3.V3) (c s : ℝ) (hu : c * c + s * s = 1)
    (hb : heldOfK (F (x.x - 2)) = commonTurn c (-s) (heldOfK (F x.x)))
    (hf : heldOfK (F (x.x + 2)) = commonTurn c s (heldOfK (F x.x))) :
    heldOfK (runK [1, 2, 2, 1, 0, 0] (alongFirstK F) x) =
      scaleHeld 64 (relativeTurn (c * c - s * s) (2 * c * s) (commonTurn c (-s) (heldOfK (F x.x)))) := by
  rw [on_a_wave_one_cycle_carries_the_components_apart_by_the_two_hop_turn F x c s hb hf,
    carrying_the_two_components_apart_is_a_common_turn_and_a_turn_of_one_against_the_other c s hu]

/-- 7. Where the two-hop turn is the one-hop turn (c, s) taken twice, the turn of B against A is (c, s)
taken four times; it is a unit turn when (c, s) is. -/
theorem on_a_wave_one_cycle_turns_one_component_against_the_other_by_the_one_hop_turn_taken_four_times
    (F : ℤ → NumK ℝ) (x : TurnRule3.V3) (c s : ℝ) (hu : c * c + s * s = 1)
    (hb : heldOfK (F (x.x - 2)) = commonTurn (c * c - s * s) (-(2 * c * s)) (heldOfK (F x.x)))
    (hf : heldOfK (F (x.x + 2)) = commonTurn (c * c - s * s) (2 * c * s) (heldOfK (F x.x))) :
    heldOfK (runK [1, 2, 2, 1, 0, 0] (alongFirstK F) x) =
        scaleHeld 64 (relativeTurn
          ((c * c - s * s) * (c * c - s * s) - (2 * c * s) * (2 * c * s))
          (2 * (c * c - s * s) * (2 * c * s))
          (commonTurn (c * c - s * s) (-(2 * c * s)) (heldOfK (F x.x)))) ∧
      ((c * c - s * s) * (c * c - s * s) - (2 * c * s) * (2 * c * s)) *
          ((c * c - s * s) * (c * c - s * s) - (2 * c * s) * (2 * c * s)) +
        (2 * (c * c - s * s) * (2 * c * s)) * (2 * (c * c - s * s) * (2 * c * s)) = 1 := by
  have hu2 : (c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) = 1 := by
    linear_combination (c * c + s * s + 1) * hu
  refine ⟨on_a_wave_one_cycle_is_a_turn_of_one_component_against_the_other_after_a_common_turn F x
    (c * c - s * s) (2 * c * s) hu2 hb hf, ?_⟩
  linear_combination
    ((c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) + 1) * hu2

/-- Two common turns, one after the other, are one common turn. -/
theorem two_common_turns_are_one (c s c' s' : ℝ) (h : Held2) :
    commonTurn c s (commonTurn c' s' h) = commonTurn (c * c' - s * s') (s * c' + c * s') h := by
  ext <;> simp only [commonTurn] <;> ring

/-- A unit common turn is undone by the turn back. -/
theorem a_unit_common_turn_is_undone_by_the_turn_back (c s : ℝ) (hu : c * c + s * s = 1) (h : Held2) :
    commonTurn c (-s) (commonTurn c s h) = h := by
  ext <;> simp only [commonTurn]
  · linear_combination h.a1 * hu
  · linear_combination h.a2 * hu
  · linear_combination h.b1 * hu
  · linear_combination h.b2 * hu

/-- 8. On a wave in which each hop on turns both components by the unit turn (c, s), one cycle read in
the K layer is sixty-four times a turn of component B against component A by (c, s) taken four times,
after a common turn back by (c, s) taken twice. -/
theorem on_a_wave_turned_by_each_hop_one_cycle_turns_one_component_against_the_other_by_four_hops
    (F : ℤ → NumK ℝ) (x : TurnRule3.V3) (c s : ℝ) (hu : c * c + s * s = 1)
    (hw : ∀ t : ℤ, heldOfK (F (t + 1)) = commonTurn c s (heldOfK (F t))) :
    heldOfK (runK [1, 2, 2, 1, 0, 0] (alongFirstK F) x) =
        scaleHeld 64 (relativeTurn
          ((c * c - s * s) * (c * c - s * s) - (2 * c * s) * (2 * c * s))
          (2 * (c * c - s * s) * (2 * c * s))
          (commonTurn (c * c - s * s) (-(2 * c * s)) (heldOfK (F x.x)))) ∧
      ((c * c - s * s) * (c * c - s * s) - (2 * c * s) * (2 * c * s)) *
          ((c * c - s * s) * (c * c - s * s) - (2 * c * s) * (2 * c * s)) +
        (2 * (c * c - s * s) * (2 * c * s)) * (2 * (c * c - s * s) * (2 * c * s)) = 1 := by
  have hu2 : (c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) = 1 := by
    linear_combination (c * c + s * s + 1) * hu
  have htwo : ∀ t : ℤ, heldOfK (F (t + 2)) =
      commonTurn (c * c - s * s) (2 * c * s) (heldOfK (F t)) := by
    intro t
    have e : t + 2 = t + 1 + 1 := by ring
    rw [e, hw (t + 1), hw t, two_common_turns_are_one]
    congr 1; ring
  have hf : heldOfK (F (x.x + 2)) = commonTurn (c * c - s * s) (2 * c * s) (heldOfK (F x.x)) :=
    htwo x.x
  have hb : heldOfK (F (x.x - 2)) =
      commonTurn (c * c - s * s) (-(2 * c * s)) (heldOfK (F x.x)) := by
    have h := htwo (x.x - 2)
    have e : x.x - 2 + 2 = x.x := by ring
    rw [e] at h
    rw [h, a_unit_common_turn_is_undone_by_the_turn_back _ _ hu2]
  exact on_a_wave_one_cycle_turns_one_component_against_the_other_by_the_one_hop_turn_taken_four_times
    F x c s hu hb hf

end APFPaper6.TurnRuleK

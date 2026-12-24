/-
name: APFVoid_each_lap_of_either_of_the_two_ways_moves_the_outermost_place_it_reaches_by_one_along_the_diagonal_and_the_joint_there_is_not_blank
title: Each lap of either of the two ways moves the outermost place it reaches by one along the diagonal, and the joint there is not blank
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held routes, Closet void/held-route-counts-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 start, firstTick, secondTick, firstBlock, secondBlock: from the original service, a tick or a lap of the first way moves the far edge one place on, a lap of the second moves its edge one place back, and what stands at the
 two edges is not nought.
note: It gives the counts of laps from the field alone. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheOutermostPlacesTheTwoWaysReachOnTheGridAndALapOfEach
import Theorems.Thm_APFVoid_four_packets_at_four_places_are_merged_by_one_fixed_paid_word_into_a_room_that_keeps_their_sum_alone_and_no_one_word_can_prepare_two_different_choices
import Definitions.Def_APFVoid_FourPacketsAtFourPlacesOnTheGridTheWordThatMergesThemAndTheQuestionAfterIt

set_option autoImplicit false

namespace Astra.RouteRim096

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ tickFirst tickSecond swapJ)

open MarkGrid (ahead behind tickField)

open TicksBeforePair (site)

private theorem up (k : Fin 3) (p : V3) : level (ahead k p) = level p + 1 := by
  fin_cases k <;> simp [level,ahead] <;> omega

private theorem down (k : Fin 3) (p : V3) : level (behind k p) = level p - 1 := by
  fin_cases k <;> simp [level,behind] <;> omega

private theorem neighbors (k : Fin 3) (p : V3) :
    behind k (ahead k p) = p ∧ ahead k (behind k p) = p := by
  fin_cases k <;> cases p <;> simp [ahead,behind]

private theorem firstBlank (k : Fin 3) (F : JField) (i j : V3)
    (a : F (behind k i) j = zeroJ) (b : F (ahead k i) j = zeroJ) :
    tickFirst k F i j = zeroJ := by simp [tickFirst,tickField,a,b,swapJ,zeroJ,MarkWorld.relay]

private theorem secondBlank (k : Fin 3) (F : JField) (i j : V3)
    (a : F i (behind k j) = zeroJ) (b : F i (ahead k j) = zeroJ) :
    tickSecond k F i j = zeroJ := by simp [tickSecond,tickField,a,b,zeroJ,MarkWorld.relay]

theorem firstTick {F : JField} {p q : V3} (h : Rim F p q) (k : Fin 3) :
    Rim (tickFirst k F) (ahead k p) q := by
  constructor
  · intro i j high
    apply firstBlank <;> apply h.first <;> simp only [up,down] at * <;> omega
  · intro i j low
    exact firstBlank _ _ _ _ (h.second _ _ low) (h.second _ _ low)
  · have outward : F (ahead k (ahead k p)) q = zeroJ := h.first _ _ (by rw [up,up]; omega)
    have same : contrast (tickFirst k F (ahead k p) q) = contrast (F p q) := by
      apply Prod.ext <;> simp [contrast,tickFirst,tickField,swapJ,(neighbors k p).1,
        outward,zeroJ,MarkWorld.relay] <;> omega
    rw [same]; exact h.live

theorem secondTick {F : JField} {p q : V3} (h : Rim F p q) (k : Fin 3) :
    Rim (tickSecond k F) p (behind k q) := by
  constructor
  · intro i j high
    exact secondBlank _ _ _ _ (h.first _ _ high) (h.first _ _ high)
  · intro i j low
    apply secondBlank <;> apply h.second <;> simp only [up,down] at * <;> omega
  · have outward : F p (behind k (behind k q)) = zeroJ := h.second _ _ (by rw [down,down]; omega)
    intro zero
    apply h.live
    have a := congrArg Prod.fst zero
    have b := congrArg Prod.snd zero
    simp [contrast,tickSecond,tickField,(neighbors k q).2,outward,zeroJ,MarkWorld.relay] at a b
    apply Prod.ext <;> simp [contrast] <;> omega

theorem firstBlock {F : JField} {a b : ℕ} (h : Rim F (diagonal a) (diagonal (-(b:ℤ)))) :
    Rim (firstLap F) (diagonal ((a+1:ℕ):ℤ)) (diagonal (-(b:ℤ))) := by
  simpa [firstLap,diagonal,ahead] using (firstTick (firstTick (firstTick h 1) 2) 0)

theorem secondBlock {F : JField} {a b : ℕ} (h : Rim F (diagonal a) (diagonal (-(b:ℤ)))) :
    Rim (secondLap F) (diagonal a) (diagonal (-((b+1:ℕ):ℤ))) := by
  have v := secondTick (secondTick (secondTick h 1) 2) 0
  simpa [secondLap,diagonal,behind,sub_eq_add_neg,add_comm] using v

theorem start : Rim Astra.EmissionMultiplicity.kept.1.2 (diagonal 0) (diagonal 0) := by
  have loc : Astra.EmissionMultiplicity.kept.1.2 = TwoWaysGrid.onlyAtJ site site
      (CornerScalar.joint Seeker.Derivation.zeroGain TwoWays.singlet) := by
    change CornerScalar.field _ (TwoWaysGrid.onlyAtJ site site TwoWays.singlet) = _
    rw [CornerScalar.localized]
  rw [loc]
  constructor
  · intro i j high
    have out : i ≠ site := by rintro rfl; exact (lt_irrefl _) high
    simp [TwoWaysGrid.onlyAtJ,out]
  · intro i j low
    have out : j ≠ site := by rintro rfl; exact (lt_irrefl _) low
    simp [TwoWaysGrid.onlyAtJ,out]
  · decide +kernel

end Astra.RouteRim096

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_two_knocks_that_go_with_each_other_split_what_is_held_into_two_halves_a_joiner_turns_one_knock_round_and_one_that_done_twice_is_the_reverse_gives_the_three_axes
title: A derivation of the two halves and of what joins them. Two knocks that go with each other split what is
 held into two halves. What joins the halves turns one of the knocks round. Its square goes with both knocks
 and is not fixed by joining. Where the joiner done twice is the reverse, three knocks follow, each turning
 the other two round, and the joinings are two-part numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 07:28 Pacific: "Proceed, but let's focus on a derivation vs the
 ruling." A direction, NOT a ruling. Statements 1 to 11 are said of any ring of processes and use no supplied
 definition. Statement 11 uses this seat's theorem of 2026-12-03 17:48 on the two-part product. The three
 controls use this seat's two arms of 2026-12-03.
status: Statements 1 to 11 are PROVED on their hypotheses, which are equations between processes and nothing
 else. No ruling is used as a hypothesis by name. The hypotheses are NOT derived here from the six inputs. The
 controls are on SUPPLIED definitions (the two arms).
statement: in words. A knock is a process that done twice is the reverse. Take two knocks that go with each
 other, and call the reverse of one after the other the hand. (1) The hand done twice is doing nothing. (2) The
 second knock is the first after the hand, and the first is the second after the hand. (3) A process that done
 twice is doing nothing splits doing nothing into two parts that do not mix. (4) On one part the two knocks are
 one and on the other each is the reverse of the other. (5) The hand is doing nothing exactly when the two
 knocks are one, and the reverse exactly when each is the other's reverse. (6) What goes with both knocks goes
 with the hand, so it joins nothing. (7) What goes with the first knock exchanges the halves exactly when it
 turns the second knock round. (8) What goes with the second knock and turns the first round exchanges the
 halves. (9) What exchanges the halves, done twice, keeps them, and a joiner that goes with the first knock,
 done twice, goes with both. (10) Where such a joiner done twice is the reverse, the second knock, the joiner
 and one after the other are three knocks, each turning the other two round, and each is the other two in
 turn. (11) Where the joiner done twice is the reverse, one whole-number mix of doing nothing and the joiner
 after another is the mix of their two-part product. Controls: on two arms three joiners go with the common
 knock and turn the knock of the side round, and done twice they are doing nothing, the reverse, and twice the
 common knock. So joining does not fix what the joiner done twice is.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_where_numbers_add_and_a_step_done_twice_is_the_reverse_whole_number_mixes_of_doing_nothing_and_the_step_follow_by_the_two_part_product_and_a_step_that_undoes_itself_does_not
import Theorems.Thm_APFSib_on_two_arms_the_knock_of_the_side_goes_with_the_common_knock_and_seen_along_the_next_axis_it_is_the_common_knock_on_one_arm_and_its_reverse_on_the_other
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace APFSib.TwoKnocksAndTheJoiner

open Matrix APFSib.ChainJoined APFPaper6.TurnRule

/-- 1. The hand done twice is doing nothing. -/
theorem the_reverse_of_one_knock_after_another_that_goes_with_it_done_twice_is_doing_nothing
    {E : Type*} [Ring E] (C S : E) (hC : C * C = -1) (hS : S * S = -1) (hCS : C * S = S * C) :
    -(C * S) * -(C * S) = 1 := by
  calc -(C * S) * -(C * S) = C * (S * C) * S := by noncomm_ring
    _ = C * (C * S) * S := by rw [← hCS]
    _ = (C * C) * (S * S) := by noncomm_ring
    _ = 1 := by rw [hC, hS]; simp

/-- 2a. The second knock is the first after the hand. -/
theorem the_second_knock_is_the_first_knock_after_the_hand
    {E : Type*} [Ring E] (C S : E) (hC : C * C = -1) :
    C * -(C * S) = S := by
  calc C * -(C * S) = -((C * C) * S) := by noncomm_ring
    _ = S := by rw [hC]; simp

/-- 2b. The first knock is the second after the hand. -/
theorem the_first_knock_is_the_second_knock_after_the_hand
    {E : Type*} [Ring E] (C S : E) (hS : S * S = -1) (hCS : C * S = S * C) :
    S * -(C * S) = C := by
  calc S * -(C * S) = -((S * C) * S) := by noncomm_ring
    _ = -((C * S) * S) := by rw [← hCS]
    _ = -(C * (S * S)) := by noncomm_ring
    _ = C := by rw [hS]; simp

/-- 3. A process that done twice is doing nothing splits doing nothing into two parts that do not mix. Each
part is written doubled, so that no half is asked of the numbers. -/
theorem a_process_that_done_twice_is_doing_nothing_splits_doing_nothing_into_two_parts_that_do_not_mix
    {E : Type*} [Ring E] (G : E) (hG : G * G = 1) :
    (1 + G) * (1 + G) = 2 * (1 + G) ∧ (1 - G) * (1 - G) = 2 * (1 - G)
      ∧ (1 + G) * (1 - G) = 0 ∧ (1 + G) + (1 - G) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (1 + G) * (1 + G) = 1 + 2 * G + G * G := by noncomm_ring
      _ = 2 * (1 + G) := by rw [hG]; noncomm_ring
  · calc (1 - G) * (1 - G) = 1 - 2 * G + G * G := by noncomm_ring
      _ = 2 * (1 - G) := by rw [hG]; noncomm_ring
  · calc (1 + G) * (1 - G) = 1 - G * G := by noncomm_ring
      _ = 0 := by rw [hG]; simp
  · rw [add_add_sub_cancel]
    exact one_add_one_eq_two

/-- 4. On one half the two knocks are one, and on the other each is the reverse of the other. -/
theorem on_one_half_the_two_knocks_are_one_and_on_the_other_each_is_the_reverse_of_the_other
    {E : Type*} [Ring E] (C S : E) (hC : C * C = -1) (hS : S * S = -1) (hCS : C * S = S * C) :
    S * (1 + -(C * S)) = C * (1 + -(C * S)) ∧ S * (1 - -(C * S)) = -(C * (1 - -(C * S))) := by
  have hSG : S * -(C * S) = C := the_first_knock_is_the_second_knock_after_the_hand C S hS hCS
  have hCG : C * -(C * S) = S := the_second_knock_is_the_first_knock_after_the_hand C S hC
  constructor
  · rw [mul_add, mul_one, hSG, mul_add, mul_one, hCG, add_comm]
  · rw [mul_sub, mul_one, hSG, mul_sub, mul_one, hCG, neg_sub]

/-- 5. The hand is doing nothing exactly when the two knocks are one, and the reverse exactly when each is the
other's reverse. So both halves are there exactly when the second knock is neither. -/
theorem the_hand_is_doing_nothing_exactly_when_the_two_knocks_are_one_and_the_reverse_exactly_when_each_is_the_others_reverse
    {E : Type*} [Ring E] (C S : E) (hC : C * C = -1) :
    (-(C * S) = 1 ↔ S = C) ∧ (-(C * S) = -1 ↔ S = -C) := by
  have h2 : C * -(C * S) = S := the_second_knock_is_the_first_knock_after_the_hand C S hC
  constructor
  · constructor
    · intro h
      rw [h, mul_one] at h2
      exact h2.symm
    · intro h
      rw [h, hC, neg_neg]
  · constructor
    · intro h
      rw [h, mul_neg, mul_one] at h2
      exact h2.symm
    · intro h
      rw [h, mul_neg, hC, neg_neg]

/-- 6. What goes with both knocks goes with the hand, so it joins nothing. -/
theorem what_goes_with_both_knocks_goes_with_the_hand
    {E : Type*} [Ring E] (C S W : E) (hWC : W * C = C * W) (hWS : W * S = S * W) :
    W * -(C * S) = -(C * S) * W := by
  calc W * -(C * S) = -((W * C) * S) := by noncomm_ring
    _ = -((C * W) * S) := by rw [hWC]
    _ = -(C * (W * S)) := by noncomm_ring
    _ = -(C * (S * W)) := by rw [hWS]
    _ = -(C * S) * W := by noncomm_ring

/-- 7. What goes with the first knock exchanges the halves exactly when it turns the second knock round. -/
theorem what_goes_with_the_first_knock_exchanges_the_halves_exactly_when_it_turns_the_second_knock_round
    {E : Type*} [Ring E] (C S W : E) (hC : C * C = -1) (hWC : W * C = C * W) :
    W * -(C * S) = -(-(C * S) * W) ↔ W * S = -(S * W) := by
  constructor
  · intro h
    have h1 : -(C * (W * S)) = C * (S * W) := by
      calc -(C * (W * S)) = -((C * W) * S) := by noncomm_ring
        _ = -((W * C) * S) := by rw [hWC]
        _ = W * -(C * S) := by noncomm_ring
        _ = -(-(C * S) * W) := h
        _ = C * (S * W) := by noncomm_ring
    calc W * S = -((C * C) * (W * S)) := by rw [hC]; simp
      _ = C * -(C * (W * S)) := by noncomm_ring
      _ = C * (C * (S * W)) := by rw [h1]
      _ = (C * C) * (S * W) := by noncomm_ring
      _ = -(S * W) := by rw [hC]; simp
  · intro h
    calc W * -(C * S) = -((W * C) * S) := by noncomm_ring
      _ = -((C * W) * S) := by rw [hWC]
      _ = -(C * (W * S)) := by noncomm_ring
      _ = -(C * -(S * W)) := by rw [h]
      _ = -(-(C * S) * W) := by noncomm_ring

/-- 8. What goes with the second knock and turns the first round exchanges the halves. -/
theorem what_goes_with_the_second_knock_and_turns_the_first_round_exchanges_the_halves
    {E : Type*} [Ring E] (C S W : E) (hWS : W * S = S * W) (hWC : W * C = -(C * W)) :
    W * -(C * S) = -(-(C * S) * W) := by
  calc W * -(C * S) = -((W * C) * S) := by noncomm_ring
    _ = -(-(C * W) * S) := by rw [hWC]
    _ = C * (W * S) := by noncomm_ring
    _ = C * (S * W) := by rw [hWS]
    _ = -(-(C * S) * W) := by noncomm_ring

/-- 9a. What exchanges the halves, done twice, keeps them. -/
theorem what_exchanges_the_halves_done_twice_keeps_them
    {E : Type*} [Ring E] (G W : E) (h : W * G = -(G * W)) :
    W * W * G = G * (W * W) := by
  calc W * W * G = W * (W * G) := by noncomm_ring
    _ = W * -(G * W) := by rw [h]
    _ = -((W * G) * W) := by noncomm_ring
    _ = -(-(G * W) * W) := by rw [h]
    _ = G * (W * W) := by noncomm_ring

/-- 9b. A joiner that goes with the first knock, done twice, goes with both knocks. -/
theorem a_joiner_that_goes_with_the_first_knock_done_twice_goes_with_both_knocks
    {E : Type*} [Ring E] (C S W : E) (hWC : W * C = C * W) (hWS : W * S = -(S * W)) :
    W * W * C = C * (W * W) ∧ W * W * S = S * (W * W) := by
  constructor
  · calc W * W * C = W * (W * C) := by noncomm_ring
      _ = W * (C * W) := by rw [hWC]
      _ = (W * C) * W := by noncomm_ring
      _ = (C * W) * W := by rw [hWC]
      _ = C * (W * W) := by noncomm_ring
  · calc W * W * S = W * (W * S) := by noncomm_ring
      _ = W * -(S * W) := by rw [hWS]
      _ = -((W * S) * W) := by noncomm_ring
      _ = -(-(S * W) * W) := by rw [hWS]
      _ = S * (W * W) := by noncomm_ring

/-- 10. Where the joiner done twice is the reverse, the second knock, the joiner and one after the other are
three knocks, each turning the other two round, and each is the other two in turn. -/
theorem where_the_joiner_done_twice_is_the_reverse_there_are_three_knocks_each_turning_the_other_two_round
    {E : Type*} [Ring E] (S W : E) (hS : S * S = -1) (hW : W * W = -1) (hWS : W * S = -(S * W)) :
    (S * W) * (S * W) = -1 ∧ (S * W) * S = -(S * (S * W)) ∧ (S * W) * W = -(W * (S * W))
      ∧ W * (S * W) = S ∧ (S * W) * S = W := by
  have e1 : S * W * S = W := by
    calc S * W * S = S * (W * S) := by noncomm_ring
      _ = S * -(S * W) := by rw [hWS]
      _ = -((S * S) * W) := by noncomm_ring
      _ = W := by rw [hS]; simp
  have e2 : W * (S * W) = S := by
    calc W * (S * W) = (W * S) * W := by noncomm_ring
      _ = -(S * W) * W := by rw [hWS]
      _ = -(S * (W * W)) := by noncomm_ring
      _ = S := by rw [hW]; simp
  refine ⟨?_, ?_, ?_, e2, e1⟩
  · calc S * W * (S * W) = (S * W * S) * W := by noncomm_ring
      _ = W * W := by rw [e1]
      _ = -1 := hW
  · rw [e1]
    calc W = -((S * S) * W) := by rw [hS]; simp
      _ = -(S * (S * W)) := by noncomm_ring
  · rw [e2]
    calc S * W * W = S * (W * W) := by noncomm_ring
      _ = -S := by rw [hW]; simp

/-- 11. Where the joiner done twice is the reverse, one whole-number mix of doing nothing and the joiner after
another is the mix of their two-part product. -/
theorem where_the_joiner_done_twice_is_the_reverse_one_joining_after_another_is_the_joining_of_their_two_part_product
    {E : Type*} [Ring E] (W : E) (hW : W * W = -1) (z w : ℤ × ℤ) (a : E) :
    z.1 • (w.1 • a + w.2 • (W * a)) + z.2 • (W * (w.1 • a + w.2 • (W * a)))
      = (gmul z w).1 • a + (gmul z w).2 • (W * a) :=
  APFSib.TwoPartFromTheReverse.where_numbers_add_and_a_step_done_twice_is_the_reverse_one_mix_of_doing_nothing_and_the_step_after_another_is_the_mix_of_their_two_part_product
    (AddMonoidHom.mulLeft W)
    (fun b => by
      show W * (W * b) = -b
      rw [← mul_assoc, hW, neg_one_mul])
    z w a

/-- Control 1. On two arms, the exchange of the arms goes with the common knock, turns the knock of the side
round, and done twice is doing nothing. -/
theorem control_the_exchange_of_the_arms_joins_the_halves_and_done_twice_is_doing_nothing :
    (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc) * knockBoth
        = knockBoth * !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
      ∧ (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc) * (knockBoth * onArm₁ - knockBoth * onArm₂)
        = -((knockBoth * onArm₁ - knockBoth * onArm₂) * !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0])
      ∧ (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)
          * !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, knockBoth, onArm₁, onArm₂])

/-- Control 2. The exchange of the arms with one arm reversed does the same, and done twice is the reverse. -/
theorem control_the_exchange_with_one_arm_reversed_joins_the_halves_and_done_twice_is_the_reverse :
    (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc) * knockBoth
        = knockBoth * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
      ∧ (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc) * (knockBoth * onArm₁ - knockBoth * onArm₂)
        = -((knockBoth * onArm₁ - knockBoth * onArm₂) * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0])
      ∧ (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)
          * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, knockBoth, onArm₁, onArm₂])

/-- Control 3. The exchange of the arms after a corner of the common knock does the same, and done twice is
twice the common knock. -/
theorem control_the_exchange_after_a_corner_joins_the_halves_and_done_twice_is_twice_the_common_knock :
    (!![0, 0, 1, -1; 0, 0, 1, 1; 1, -1, 0, 0; 1, 1, 0, 0] : Proc) * knockBoth
        = knockBoth * !![0, 0, 1, -1; 0, 0, 1, 1; 1, -1, 0, 0; 1, 1, 0, 0]
      ∧ (!![0, 0, 1, -1; 0, 0, 1, 1; 1, -1, 0, 0; 1, 1, 0, 0] : Proc) * (knockBoth * onArm₁ - knockBoth * onArm₂)
        = -((knockBoth * onArm₁ - knockBoth * onArm₂) * !![0, 0, 1, -1; 0, 0, 1, 1; 1, -1, 0, 0; 1, 1, 0, 0])
      ∧ (!![0, 0, 1, -1; 0, 0, 1, 1; 1, -1, 0, 0; 1, 1, 0, 0] : Proc)
          * !![0, 0, 1, -1; 0, 0, 1, 1; 1, -1, 0, 0; 1, 1, 0, 0] = knockBoth + knockBoth := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, knockBoth, onArm₁, onArm₂])

end APFSib.TwoKnocksAndTheJoiner

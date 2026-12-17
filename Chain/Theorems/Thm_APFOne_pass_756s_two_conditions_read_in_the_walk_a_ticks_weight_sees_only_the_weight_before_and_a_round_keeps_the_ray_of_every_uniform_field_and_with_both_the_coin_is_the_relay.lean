/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 763; research, record 196)
name: APFOne_pass_756s_two_conditions_read_in_the_walk_a_ticks_weight_sees_only_the_weight_before_and_a_round_keeps_the_ray_of_every_uniform_field_and_with_both_the_coin_is_the_relay
title: Pass 756's two conditions read in the walk: a tick's weight sees only the weight before, a round keeps the ray
 of every field the same at every place, and with both the coin is the relay or its mirror
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:33 Pacific: "Agree ... Good, proceed", on this seat's item 2; then
 20:40 "Proceed". Used: pass 756's coin, its two conditions, its moves and its theorem 1.
status: PROVED; research rows under record 196.
statement: (1) A coin's weight after, for any two-part number. (2) For every coin of quarter turns, doubling the weight
 is the same as doubling every two-part number's weight, and (3) the same as a weight after that sees only the weight
 before. (4) A coin keeps every ray exactly when it is a multiple of one. (5) The moves summed are the cube. (6) So
 the round brings the frame back exactly when the moves summed keep every ray; that a round on a field the same
 at every place is the moves summed is read off pass 756's moves by hand. (7) For a coin of quarter turns that
 doubles the weight, that is the same as two rounds being the knock, one way or the other. (8) Every frame of the
 relay or of its mirror meets both. (9) So a coin of quarter turns meets both readings exactly when it is a frame of
 the relay or of its mirror. (10) Control: a coin that doubles the weight but whose round does not keep every ray, and
 a coin that does not double the weight.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.Def_APFOne_ATwoPartNumbersWeightACoinActingOnItAWeightThatSeesOnlyTheWeightBeforeAndACoinThatKeepsTheRayOfEveryTwoPartNumber
import Theorems.Thm_APFOne_the_relay_derived_every_coin_of_quarter_turns_that_doubles_weight_and_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_its_mirror_and_two_rounds_are_the_knock
set_option autoImplicit false

namespace APFOne.Coins

/-- 1. **A coin's weight after**, for any two-part number: the column weights times the weights before, and twice the
columns' cross number against the two parts' cross number. -/
theorem a_coins_weight_after (M : M2) (x y : GI) :
    wt2 (mvec M x y) = (gnorm M.a + gnorm M.c) * gnorm x + (gnorm M.b + gnorm M.d) * gnorm y
      + 2 * ((gadd (gmul (gconj M.a) M.b) (gmul (gconj M.c) M.d)).re * (x.re * y.re + x.im * y.im)
        - (gadd (gmul (gconj M.a) M.b) (gmul (gconj M.c) M.d)).im * (x.re * y.im - x.im * y.re)) := by
  simp only [wt2, mvec, gnorm, gadd, gmul, gconj]
  ring

theorem a_quarter_turn_has_weight_one (k : Fin 4) : gnorm (qturn k) = 1 := by
  revert k; decide

theorem a_gaussian_integer_with_no_parts_is_zero (z : GI) (h1 : z.re = 0) (h2 : z.im = 0) : z = gzero := by
  cases z; simp only [gzero, GI.mk.injEq]; exact ⟨h1, h2⟩

theorem a_quarter_turn_coins_weight_after (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) (x y : GI) :
    wt2 (mvec (coin e) x y) = 2 * wt2 (x, y)
      + 2 * ((gadd (gmul (gconj (coin e).a) (coin e).b) (gmul (gconj (coin e).c) (coin e).d)).re * (x.re * y.re + x.im * y.im)
        - (gadd (gmul (gconj (coin e).a) (coin e).b) (gmul (gconj (coin e).c) (coin e).d)).im * (x.re * y.im - x.im * y.re)) := by
  rw [a_coins_weight_after]
  simp only [coin, a_quarter_turn_has_weight_one, wt2]
  ring

/-- 2. **For every coin of quarter turns, doubling the weight is doubling every two-part number's weight.** -/
theorem a_quarter_turn_coin_doubles_the_weight_exactly_when_it_doubles_every_two_part_numbers_weight
    (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    DoublesWeight (coin e) ↔ ∀ x y : GI, wt2 (mvec (coin e) x y) = 2 * wt2 (x, y) := by
  constructor
  · intro h x y
    rw [a_quarter_turn_coins_weight_after]; unfold DoublesWeight at h; rw [h]; simp [gzero]
  · intro h
    have h1 := h ⟨1, 0⟩ ⟨1, 0⟩
    have h2 := h ⟨1, 0⟩ ⟨0, 1⟩
    rw [a_quarter_turn_coins_weight_after] at h1 h2
    unfold DoublesWeight
    apply a_gaussian_integer_with_no_parts_is_zero
    · linarith
    · linarith

/-- 3. **For every coin of quarter turns, doubling the weight is a weight after that sees only the weight before.** -/
theorem a_quarter_turn_coin_doubles_the_weight_exactly_when_its_weight_after_sees_only_the_weight_before
    (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    DoublesWeight (coin e) ↔ WeightSeesOnlyWeight (coin e) := by
  constructor
  · intro h x y x' y' hw
    rw [(a_quarter_turn_coin_doubles_the_weight_exactly_when_it_doubles_every_two_part_numbers_weight e).1 h,
      (a_quarter_turn_coin_doubles_the_weight_exactly_when_it_doubles_every_two_part_numbers_weight e).1 h, hw]
  · intro h
    have h1 := h ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨-1, 0⟩ (by decide)
    have h2 := h ⟨1, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨0, -1⟩ (by decide)
    rw [a_quarter_turn_coins_weight_after, a_quarter_turn_coins_weight_after] at h1 h2
    simp only [wt2, gnorm] at h1 h2
    norm_num at h1 h2
    unfold DoublesWeight
    apply a_gaussian_integer_with_no_parts_is_zero
    · linarith
    · linarith

/-- 4. **A coin keeps every ray exactly when it is a multiple of one.** -/
theorem a_coin_keeps_every_ray_exactly_when_it_is_a_multiple_of_one (M : M2) :
    KeepsEveryRay M ↔ (M.b = gzero ∧ M.c = gzero ∧ M.a = M.d) := by
  constructor
  · intro h
    obtain ⟨g1, h1⟩ := h ⟨1, 0⟩ gzero
    obtain ⟨g2, h2⟩ := h gzero ⟨1, 0⟩
    obtain ⟨g3, h3⟩ := h ⟨1, 0⟩ ⟨1, 0⟩
    obtain ⟨a, b, c, d⟩ := M
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
    obtain ⟨p1, q1⟩ := g1; obtain ⟨p2, q2⟩ := g2; obtain ⟨p3, q3⟩ := g3
    simp only [mvec, gadd, gmul, gzero, Prod.mk.injEq, GI.mk.injEq] at h1 h2 h3 ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  · rintro ⟨hb, hc, had⟩ x y
    refine ⟨M.a, ?_⟩
    obtain ⟨a, b, c, d⟩ := M
    simp only at hb hc had
    subst hb hc had
    obtain ⟨a1, a2⟩ := a; obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only [mvec, gadd, gmul, gzero, Prod.mk.injEq, GI.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

theorem the_product_spreads_over_a_sum_on_the_right (A B C : M2) :
    mmul A (madd B C) = madd (mmul A B) (mmul A C) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩⟩ := A
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8⟩⟩ := B
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩, ⟨c7, c8⟩⟩ := C
  simp only [mmul, madd, gadd, gmul, M2.mk.injEq, GI.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

theorem the_product_spreads_over_a_sum_on_the_left (A B C : M2) :
    mmul (madd A B) C = madd (mmul A C) (mmul B C) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩⟩ := A
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8⟩⟩ := B
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩, ⟨c7, c8⟩⟩ := C
  simp only [mmul, madd, gadd, gmul, M2.mk.injEq, GI.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

theorem the_two_parts_make_one : madd (partM true) (partM false) = mone := by decide

theorem one_times_a_coin (A : M2) : mmul mone A = A := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩⟩ := A
  simp only [mmul, mone, gadd, gmul, gzero, M2.mk.injEq, GI.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

theorem a_coin_times_one (A : M2) : mmul A mone = A := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩⟩ := A
  simp only [mmul, mone, gadd, gmul, gzero, M2.mk.injEq, GI.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

/-- 5. **The moves summed are the cube**, for every coin. -/
theorem the_moves_summed_are_the_cube (M : M2) : moment0 M = mpow M 3 := by
  simp only [moment0, bsumM, moveM, ← the_product_spreads_over_a_sum_on_the_right,
    ← the_product_spreads_over_a_sum_on_the_left, the_two_parts_make_one, one_times_a_coin, mpow,
    a_coin_times_one]

/-- 6. **So the round brings the frame back exactly when the moves summed keep every ray.** -/
theorem the_round_brings_the_frame_back_exactly_when_the_moves_summed_keep_every_ray (M : M2) :
    RoundBringsFrameBack M ↔ KeepsEveryRay (moment0 M) := by
  rw [the_moves_summed_are_the_cube, a_coin_keeps_every_ray_exactly_when_it_is_a_multiple_of_one]
  rfl

/-- 7. **For a coin of quarter turns that doubles the weight, the round brings the frame back exactly when two rounds
are the knock, one way or the other**, scaled by eight. -/
theorem for_a_quarter_turn_coin_that_doubles_the_weight_the_round_brings_the_frame_back_exactly_when_two_rounds_are_the_knock_one_way_or_the_other :
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, DoublesWeight (coin e) →
      (RoundBringsFrameBack (coin e) ↔
        (mpow (coin e) 6 = mscal ⟨0, 8⟩ mone ∨ mpow (coin e) 6 = mscal ⟨0, -8⟩ mone)) := by
  decide +kernel

/-- 8. **Every frame of the relay or of its mirror doubles the weight and brings the frame back.** -/
theorem every_frame_of_the_relay_or_of_its_mirror_doubles_the_weight_and_brings_the_frame_back :
    ∀ u v n : Fin 4,
      DoublesWeight (frame u v n relayM) ∧ RoundBringsFrameBack (frame u v n relayM) ∧
      DoublesWeight (frame u v n mirrorM) ∧ RoundBringsFrameBack (frame u v n mirrorM) := by
  decide +kernel

/-- 9. **A coin of quarter turns whose weight after sees only the weight before, and whose moves summed keep every
ray, is exactly a frame of the relay or of its mirror.** -/
theorem a_quarter_turn_coin_meets_both_readings_exactly_when_it_is_a_frame_of_the_relay_or_of_its_mirror
    (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (WeightSeesOnlyWeight (coin e) ∧ KeepsEveryRay (moment0 (coin e))) ↔
      ((∃ u v n : Fin 4, coin e = frame u v n relayM) ∨ (∃ u v n : Fin 4, coin e = frame u v n mirrorM)) := by
  rw [← a_quarter_turn_coin_doubles_the_weight_exactly_when_its_weight_after_sees_only_the_weight_before,
    ← the_round_brings_the_frame_back_exactly_when_the_moves_summed_keep_every_ray]
  constructor
  · rintro ⟨h1, h2⟩
    exact every_coin_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_of_its_mirror e h1 h2
  · rintro (⟨u, v, n, h⟩ | ⟨u, v, n, h⟩) <;> rw [h]
    · exact ⟨(every_frame_of_the_relay_or_of_its_mirror_doubles_the_weight_and_brings_the_frame_back u v n).1,
        (every_frame_of_the_relay_or_of_its_mirror_doubles_the_weight_and_brings_the_frame_back u v n).2.1⟩
    · exact ⟨(every_frame_of_the_relay_or_of_its_mirror_doubles_the_weight_and_brings_the_frame_back u v n).2.2.1,
        (every_frame_of_the_relay_or_of_its_mirror_doubles_the_weight_and_brings_the_frame_back u v n).2.2.2⟩

/-- 10. **Control.** The even split with one sign turned doubles the weight, but its round does not bring the frame
back: two ticks of it are plain twice one. The coin of four ones does not double the weight. -/
theorem control_a_coin_that_doubles_the_weight_whose_round_does_not_keep_every_ray_and_a_coin_that_does_not_double :
    DoublesWeight (coin (0, 0, 0, 2)) ∧ ¬ RoundBringsFrameBack (coin (0, 0, 0, 2)) ∧
      mpow (coin (0, 0, 0, 2)) 2 = mscal ⟨2, 0⟩ mone ∧ ¬ DoublesWeight (coin (0, 0, 0, 0)) := by
  decide +kernel

end APFOne.Coins

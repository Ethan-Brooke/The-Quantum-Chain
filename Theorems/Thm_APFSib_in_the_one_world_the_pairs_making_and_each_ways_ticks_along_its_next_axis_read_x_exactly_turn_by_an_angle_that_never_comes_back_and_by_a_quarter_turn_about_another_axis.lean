/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_in_the_one_world_the_pairs_making_and_each_ways_ticks_along_its_next_axis_read_x_exactly_turn_by_an_angle_that_never_comes_back_and_by_a_quarter_turn_about_another_axis
title: Bolted to the one world. In the quarter-turn one world a way's tick runs along that way's next axis through its own links, and the world's word of the pair's making and a tick of each way is exactly the joint computation read here; with the second way at both parts one it reads the first way's x exactly, through each way's own links. Under the tube form: four ticks of the first way land at (1,0,1) with the map [[i, 1], [-i, 1]], and after the pair's mark and a read of the second way leave a quarter turn about another axis; thirteen ticks of the second way leave the coin 8 + 12i, -8 + 12i, whose turn never comes back to a quarter turn; five ticks leave the quarter coin -2i, 2
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 22:57 Pacific: "Can we bolt this to one world and close the final
 gaps?". The quarter-turn one world (Def_APFOne_TheQuarterTurnOneWorld…: actQ, actQO; each way's tick along the
 context's next axis, c.1 + 1 or c.2 + 1, through that way's own links); the one world's fragments (APFOne.Fr.grid);
 the tied grid's fragments (mkPair, tick1, tick2); this seat's file of 22:55 (APFSib.WorldsWords), whose general
 lemmas are used here; the joint's runFirst and runSecond.
status: Theorems about the one world as filed, through any links unless the tube form is named. Nothing is derived
 from the inputs.
statement: in words.
 1. (the_worlds_word_on_the_grid, the_worlds_word_in_the_one_world, the_worlds_ticks) In the quarter-turn one world,
    whatever the marks' context: a tick of the first way is the tick through the first way's links along its next
    axis, and likewise for the second; the word of the pair's making at p, a tick of the first way and a tick of the
    second leaves exactly madePairF followed by those two ticks. All rfl.
 2. (the_x_reading_through_each_ways_own_links, from xg_same_AA to xg_opp_BB) With the second way at both parts one,
    after that word, the grouped outcomes weigh four times the squared length of the first way's two parts' sum, and
    four times that of their difference, through each way's own links and along each way's own axis.
 3. (runFirst_columns, tick_cmul, run_cmul, onlyAt_cmul) A word of the first way on a joint acts column by column, and
    ticks commute with multiplying by a whole complex number.
 4. (four_ticks_from_e1, four_ticks_from_e2, the_one_worlds_quarter_turn_about_another_axis) Under the tube form,
    the one world's four ticks of the first way from context 0 (axes 1, 2, 0, 1) from the origin land at (1,0,1) with
    [[i, 1], [-i, 1]]. After the pair's mark with the second way at A and B, those four ticks and a tick of the second
    way found ahead, the first way is left at (1,0,1) with i(αA + βB) and i(βB - αA), up to a turn by the link.
 5. (the_one_worlds_quarter_coin) Five ticks from context 0 from the unit number against the axis at (-1,0,0) leave
    at the origin -2i and 2.
 6. (the_one_worlds_irrational_coin, the_one_worlds_irrational_turn_never_comes_back, the_one_worlds_irrational_turn)
    Thirteen ticks from context 1 from the unit number with the axis at (0,0,1) leave at the origin 8 + 12i and
    -8 + 12i; for every positive n and every m, (-2 + 3i)^n is not i^m (2 + 3i)^n, nor the other way about (modulo
    thirteen, with i read as five); and after the pair's mark and a read of the second way, the first way is left
    with its parts times 8 + 12i and times i(-8 + 12i), up to a turn by the link.
note: Restated on 2026-11-29 under inputs revision 2026-11-28.1, the gate as moved that morning; no statement or proof
 changed. The one computation of 6 takes about two and a half minutes to check and has its heartbeat limit raised.
 Not typed here: that a miss of 4 (the first way found at another place) leaves the number on the second way,
 turned; by hand every other outcome of the four ticks is one path, and the exact search agrees. Not typed: the one
 way at a place as a fragment read by families of the one world's words, with items (i) to (iv); and the limit.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_worlds_words_with_the_tie_read_x_exactly_through_any_links_turn_a_way_by_a_second_ways_number_and_at_even_links_every_number_has_its_parts_a_quarter_turn_apart
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.OneWorldWords
open APFBridge APFSib.WorldsWords

/-- Same side, both ahead: the squared length of the difference. -/
theorem xg_same_AA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k1 p) (ahead k2 p)).1) = Complex.normSq (cpart true v - cpart false v) := by
  rw [(second_ahead k2 l2 _ (ahead k1 p) p).1, (first_ahead k1 l1 _ p p).1, (first_ahead k1 l1 _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tt, pair_ff, e11_true, e11_false]
  have e : Complex.I ^ (l2 p).val * (Complex.I ^ (l1 p).val * (cpart true v * 1 + Complex.I * 0) + Complex.I * (Complex.I ^ (l1 p).val * (0 + Complex.I * (cpart false v * 1)))) =
      Complex.I ^ (l2 p).val * (Complex.I ^ (l1 p).val * (Complex.I ^ 0 * (cpart true v - cpart false v))) := by
    linear_combination ((Complex.I ^ (l2 p).val * Complex.I ^ (l1 p).val * cpart false v)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Same side, the first ahead and the second behind: the squared length of the sum. -/
theorem xg_same_AB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k1 p) (behind k2 p)).1) = Complex.normSq (cpart true v + cpart false v) := by
  rw [(second_behind k2 l2 _ (ahead k1 p) p).1, (first_ahead k1 l1 _ p p).1, (first_ahead k1 l1 _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tt, pair_ff, e11_true, e11_false]
  have e : Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (l1 p).val * (cpart true v * 1 + Complex.I * 0) - Complex.I * (Complex.I ^ (l1 p).val * (0 + Complex.I * (cpart false v * 1)))) =
      Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (l1 p).val * (Complex.I ^ 0 * (cpart true v + cpart false v))) := by
    linear_combination (-(Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (l1 p).val * cpart false v)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Same side, the first behind and the second ahead: the squared length of the sum. -/
theorem xg_same_BA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k1 p) (ahead k2 p)).2) = Complex.normSq (cpart true v + cpart false v) := by
  rw [(second_ahead k2 l2 _ (behind k1 p) p).2, (first_behind k1 l1 _ p p).1, (first_behind k1 l1 _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tt, pair_ff, e11_true, e11_false]
  have e : Complex.I ^ (l2 p).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (cpart true v * 1 - Complex.I * 0) + Complex.I * (Complex.I ^ (-(l1 (behind k1 p))).val * (0 - Complex.I * (cpart false v * 1)))) =
      Complex.I ^ (l2 p).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (Complex.I ^ 0 * (cpart true v + cpart false v))) := by
    linear_combination (-(Complex.I ^ (l2 p).val * Complex.I ^ (-(l1 (behind k1 p))).val * cpart false v)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Same side, both behind: the squared length of the difference. -/
theorem xg_same_BB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k1 p) (behind k2 p)).2) = Complex.normSq (cpart true v - cpart false v) := by
  rw [(second_behind k2 l2 _ (behind k1 p) p).2, (first_behind k1 l1 _ p p).1, (first_behind k1 l1 _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tt, pair_ff, e11_true, e11_false]
  have e : Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (cpart true v * 1 - Complex.I * 0) - Complex.I * (Complex.I ^ (-(l1 (behind k1 p))).val * (0 - Complex.I * (cpart false v * 1)))) =
      Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (Complex.I ^ 0 * (cpart true v - cpart false v))) := by
    linear_combination ((Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (-(l1 (behind k1 p))).val * cpart false v)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Opposite sides, both ahead: the squared length of the sum. -/
theorem xg_opp_AA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k1 p) (ahead k2 p)).1) = Complex.normSq (cpart true v + cpart false v) := by
  rw [(second_ahead k2 l2 _ (ahead k1 p) p).1, (first_ahead k1 l1 _ p p).1, (first_ahead k1 l1 _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tf, pair_ft, e11_true, e11_false]
  have e : Complex.I ^ (l2 p).val * (Complex.I ^ (l1 p).val * (0 + Complex.I * (cpart false v * 1)) + Complex.I * (Complex.I ^ (l1 p).val * (cpart true v * 1 + Complex.I * 0))) =
      Complex.I ^ (l2 p).val * (Complex.I ^ (l1 p).val * (Complex.I ^ 1 * (cpart true v + cpart false v))) := by
    linear_combination (0) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Opposite sides, the first ahead and the second behind: the squared length of the difference. -/
theorem xg_opp_AB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k1 p) (behind k2 p)).1) = Complex.normSq (cpart true v - cpart false v) := by
  rw [(second_behind k2 l2 _ (ahead k1 p) p).1, (first_ahead k1 l1 _ p p).1, (first_ahead k1 l1 _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tf, pair_ft, e11_true, e11_false]
  have e : Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (l1 p).val * (0 + Complex.I * (cpart false v * 1)) - Complex.I * (Complex.I ^ (l1 p).val * (cpart true v * 1 + Complex.I * 0))) =
      Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (l1 p).val * (Complex.I ^ 3 * (cpart true v - cpart false v))) := by
    linear_combination (-(Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (l1 p).val * (cpart true v - cpart false v) * Complex.I)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Opposite sides, the first behind and the second ahead: the squared length of the difference. -/
theorem xg_opp_BA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k1 p) (ahead k2 p)).2) = Complex.normSq (cpart true v - cpart false v) := by
  rw [(second_ahead k2 l2 _ (behind k1 p) p).2, (first_behind k1 l1 _ p p).1, (first_behind k1 l1 _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tf, pair_ft, e11_true, e11_false]
  have e : Complex.I ^ (l2 p).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (0 - Complex.I * (cpart false v * 1)) + Complex.I * (Complex.I ^ (-(l1 (behind k1 p))).val * (cpart true v * 1 - Complex.I * 0))) =
      Complex.I ^ (l2 p).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (Complex.I ^ 1 * (cpart true v - cpart false v))) := by
    linear_combination (0) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Opposite sides, both behind: the squared length of the sum. -/
theorem xg_opp_BB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k1 p) (behind k2 p)).2) = Complex.normSq (cpart true v + cpart false v) := by
  rw [(second_behind k2 l2 _ (behind k1 p) p).2, (first_behind k1 l1 _ p p).1, (first_behind k1 l1 _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tf, pair_ft, e11_true, e11_false]
  have e : Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (0 - Complex.I * (cpart false v * 1)) - Complex.I * (Complex.I ^ (-(l1 (behind k1 p))).val * (cpart true v * 1 - Complex.I * 0))) =
      Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (Complex.I ^ 3 * (cpart true v + cpart false v))) := by
    linear_combination (-(Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (-(l1 (behind k1 p))).val * (cpart true v + cpart false v) * Complex.I)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- The x-reading through each way's own links and along each way's own axis, assembled as in `the_x_reading`. -/
theorem the_x_reading_through_each_ways_own_links (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
        (ahead k1 p) (behind k2 p)).1) + Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
        (behind k1 p) (ahead k2 p)).2) +
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
        (ahead k1 p) (ahead k2 p)).1) + Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
        (behind k1 p) (behind k2 p)).2) =
      4 * Complex.normSq (cpart true v + cpart false v) ∧
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
        (ahead k1 p) (ahead k2 p)).1) + Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
        (behind k1 p) (behind k2 p)).2) +
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
        (ahead k1 p) (behind k2 p)).1) + Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
        (behind k1 p) (ahead k2 p)).2) =
      4 * Complex.normSq (cpart true v - cpart false v) := by
  refine ⟨?_, ?_⟩
  · rw [xg_same_AB, xg_same_BA, xg_opp_AA, xg_opp_BB]; ring
  · rw [xg_same_AA, xg_same_BB, xg_opp_AB, xg_opp_BA]; ring

/-- The bolt: in the quarter-turn variant of the grid, the world's word of three fragments (the making of the pair's
mark at p, a tick of the first way, a tick of the second) leaves on the joint exactly the two ticks through each way's
own links, along each way's next axis, after `madePairF`. -/
theorem the_worlds_word_on_the_grid (c : APFPaper6.TiedGrid.Ctx) (p : V3) (u : Bool) (x : APFOne.Quarter.SQ) :
    (APFOne.Quarter.actQ (APFPaper6.TiedGrid.Fr.tick2 (c.1 + 1, c.2))
      (APFOne.Quarter.actQ (APFPaper6.TiedGrid.Fr.tick1 c)
        (APFOne.Quarter.actQ (APFPaper6.TiedGrid.Fr.mkPair c p u) x))).1.2 =
    APFSib.Links.tickSecondThrough (c.2 + 1) (x.2.2 (c.2 + 1))
      (APFSib.Links.tickFirstThrough (c.1 + 1) (x.2.1 (c.1 + 1))
        (APFPaper6.TwoWaysGrid.madePairF p u x.1.2)) := rfl

/-- The same word as fragments of the quarter-turn one world, whatever the marks' context. -/
theorem the_worlds_word_in_the_one_world (c : APFPaper6.TiedGrid.Ctx) (b : APFOne.MCtx) (p : V3) (u : Bool)
    (x : APFOne.Quarter.StQ (c, b)) :
    (APFOne.Quarter.actQO (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 (c.1 + 1, c.2)))
      (APFOne.Quarter.actQO (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick1 c))
        (APFOne.Quarter.actQO (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.mkPair c p u)) x))).1.1.2 =
    APFSib.Links.tickSecondThrough (c.2 + 1) (x.1.2.2 (c.2 + 1))
      (APFSib.Links.tickFirstThrough (c.1 + 1) (x.1.2.1 (c.1 + 1))
        (APFPaper6.TwoWaysGrid.madePairF p u x.1.1.2)) := rfl

/-- One tick of the first way in the one world is the tick through its own links along its next axis; and of the
second way likewise. Words of either way in the one world are these, one after another, each along the next axis. -/
theorem the_worlds_ticks (c : APFPaper6.TiedGrid.Ctx) (b : APFOne.MCtx) (x : APFOne.Quarter.StQ (c, b)) :
    (APFOne.Quarter.actQO (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick1 c)) x).1.1.2 =
      APFSib.Links.tickFirstThrough (c.1 + 1) (x.1.2.1 (c.1 + 1)) x.1.1.2 ∧
    (APFOne.Quarter.actQO (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 c)) x).1.1.2 =
      APFSib.Links.tickSecondThrough (c.2 + 1) (x.1.2.2 (c.2 + 1)) x.1.1.2 := ⟨rfl, rfl⟩

theorem w2 : (2 : ZMod 4).val = 2 := rfl

/-- Under the tube form, the one world's word of the first way's four ticks from context 0, along the axes 1, 2, 0,
1, from the unit number with the axis at the origin, leaves at (1,0,1) the parts i and minus i. -/
theorem four_ticks_from_e1 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 0, 1⟩ =
      ⟨0, 1, 0, -1⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, iTurn, turnInPlace, qmul, e1]

/-- From the unit number against the axis, the parts one and one: so the four ticks land at (1,0,1) with the map
[[i, 1], [-i, 1]], which is the square root of two times a turn and not a multiplication of the two parts. -/
theorem four_ticks_from_e2 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 0, 1⟩ =
      ⟨1, 0, 1, 0⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, iTurn, turnInPlace, qmul, e2]

/-- The one world's quarter coin: from the unit number against the axis at (-1,0,0), five ticks from context 0, along
1, 2, 0, 1, 2, leave at the origin the parts -2i and 2. -/
theorem the_one_worlds_quarter_coin :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1, 2].map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, 0, 0⟩ e2) ⟨0, 0, 0⟩ =
      ⟨0, -2, 2, 0⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, iTurn, turnInPlace, qmul, e2]

set_option maxHeartbeats 20000000 in
/-- The one world's irrational coin: from the unit number with the axis at (0,0,1), thirteen ticks from context 1,
along 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, leave at the origin the parts 8 + 12i and -8 + 12i. -/
theorem the_one_worlds_irrational_coin :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 1⟩ e1) ⟨0, 0, 0⟩ = ⟨8, 12, -8, 12⟩ := by
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, w2, iTurn, turnInPlace, qmul, e1]

theorem m13_x : (Zsqrtd.lift ⟨(5 : ZMod 13), by decide⟩ : GaussianInt →+* ZMod 13) ⟨-2, 3⟩ = 0 := by
  rw [Zsqrtd.lift_apply_apply]; decide
theorem m13_y : (Zsqrtd.lift ⟨(5 : ZMod 13), by decide⟩ : GaussianInt →+* ZMod 13) ⟨2, 3⟩ = 4 := by
  rw [Zsqrtd.lift_apply_apply]; decide
theorem m13_j : (Zsqrtd.lift ⟨(5 : ZMod 13), by decide⟩ : GaussianInt →+* ZMod 13) ⟨0, 1⟩ = 5 := by
  rw [Zsqrtd.lift_apply_apply]; decide
theorem toC_x13 : GaussianInt.toComplex ⟨-2, 3⟩ = -2 + 3 * Complex.I := by
  apply Complex.ext <;> simp [GaussianInt.toComplex_def₂]
theorem toC_y13 : GaussianInt.toComplex ⟨2, 3⟩ = 2 + 3 * Complex.I := by
  apply Complex.ext <;> simp [GaussianInt.toComplex_def₂]

/-- The one world's irrational coin never comes back to a quarter turn: its parts are four times 2 + 3i and four
times -2 + 3i, and for every positive n and every m, (-2 + 3i)^n is not i^m (2 + 3i)^n, nor the other way about. Read
modulo thirteen, with i read as five, -2 + 3i is nought and 2 + 3i is four. -/
theorem the_one_worlds_irrational_turn_never_comes_back (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (-2 + 3 * Complex.I) ^ n ≠ Complex.I ^ m * (2 + 3 * Complex.I) ^ n ∧
    (2 + 3 * Complex.I) ^ n ≠ Complex.I ^ m * (-2 + 3 * Complex.I) ^ n := by
  set f : GaussianInt →+* ZMod 13 := Zsqrtd.lift ⟨(5 : ZMod 13), by decide⟩
  have : Fact (1 < 13) := ⟨by decide⟩
  have u5 : IsUnit (5 : ZMod 13) := ⟨⟨5, 8, by decide, by decide⟩, rfl⟩
  have u4 : IsUnit (4 : ZMod 13) := ⟨⟨4, 10, by decide, by decide⟩, rfl⟩
  have hz : (0 : ZMod 13) ^ n = 0 := zero_pow hn.ne'
  constructor
  · intro h
    rw [← toC_x13, ← toC_y13, ← toC_j, ← map_pow, ← map_pow, ← map_pow, ← map_mul] at h
    have h' := congrArg f (GaussianInt.toComplex_injective h)
    rw [map_pow, map_mul, map_pow, map_pow, m13_x, m13_y, m13_j, hz] at h'
    exact ((u5.pow m).mul (u4.pow n)).ne_zero h'.symm
  · intro h
    rw [← toC_x13, ← toC_y13, ← toC_j, ← map_pow, ← map_pow, ← map_pow, ← map_mul] at h
    have h' := congrArg f (GaussianInt.toComplex_injective h)
    rw [map_pow, map_mul, map_pow, map_pow, m13_x, m13_y, m13_j, hz, mul_zero] at h'
    exact (u4.pow n).ne_zero h'

theorem swapJ_swapJ (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.swapJ J) = J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  rfl

/-- A word of ticks of the first way on a joint acts column by column: where the second way is at q2, the first way's
field with the second on the side with its axis, and with it on the side against, are each run as one way's field. -/
theorem runFirst_columns (L : APFOne.Quarter.LinksQ) : ∀ (ks : List (Fin 3)) (Φ : APFPaper6.TwoWaysGrid.JField) (q1 q2 : V3),
    (APFPaper6.TwoWaysGrid.swapJ (APFOne.TubeJoint.runFirst L (ks.map APFOne.Mirror.OneStep.tick) Φ q1 q2)).1 =
      APFOne.Mirror.runThrough L (ks.map APFOne.Mirror.OneStep.tick) (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' q2)).1) q1 ∧
    (APFPaper6.TwoWaysGrid.swapJ (APFOne.TubeJoint.runFirst L (ks.map APFOne.Mirror.OneStep.tick) Φ q1 q2)).2 =
      APFOne.Mirror.runThrough L (ks.map APFOne.Mirror.OneStep.tick) (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' q2)).2) q1
  | [], _, _, _ => ⟨rfl, rfl⟩
  | k :: ks, Φ, q1, q2 => by
    simp only [List.map_cons, APFOne.TubeJoint.runFirst, APFOne.Mirror.runThrough]
    have e1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (APFSib.Links.tickFirstThrough k (L k) Φ p' q2)).1) =
        tickThrough k (L k) (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' q2)).1) := by
      funext p'; simp only [APFSib.Links.tickFirstThrough, swapJ_swapJ]
    have e2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (APFSib.Links.tickFirstThrough k (L k) Φ p' q2)).2) =
        tickThrough k (L k) (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' q2)).2) := by
      funext p'; simp only [APFSib.Links.tickFirstThrough, swapJ_swapJ]
    obtain ⟨h1, h2⟩ := runFirst_columns L ks (APFSib.Links.tickFirstThrough k (L k) Φ) q1 q2
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩

/-- A tick through links commutes with multiplying every number by one whole complex number. -/
theorem tick_cmul (k : Fin 3) (lnk : V3 → ZMod 4) (c1 c2 : ℤ) (ψ : V3 → Num4) :
    tickThrough k lnk (fun q => APFPaper6.TwoWays.cmul c1 c2 (ψ q)) =
      fun q => APFPaper6.TwoWays.cmul c1 c2 (tickThrough k lnk ψ q) := by
  funext q
  apply num4_of_cpart
  · rw [cpart_tick_true, cpart_cmul, cpart_cmul, cpart_cmul, cpart_tick_true]; ring
  · rw [cpart_tick_false, cpart_cmul, cpart_cmul, cpart_cmul, cpart_tick_false]; ring

theorem run_cmul (L : APFOne.Quarter.LinksQ) : ∀ (ks : List (Fin 3)) (c1 c2 : ℤ) (ψ : V3 → Num4),
    APFOne.Mirror.runThrough L (ks.map APFOne.Mirror.OneStep.tick) (fun q => APFPaper6.TwoWays.cmul c1 c2 (ψ q)) =
      fun q => APFPaper6.TwoWays.cmul c1 c2 (APFOne.Mirror.runThrough L (ks.map APFOne.Mirror.OneStep.tick) ψ q)
  | [], _, _, _ => rfl
  | k :: ks, c1, c2, ψ => by
    simp only [List.map_cons, APFOne.Mirror.runThrough]
    rw [tick_cmul]
    exact run_cmul L ks c1 c2 (tickThrough k (L k) ψ)

theorem onlyAt_cmul (p : V3) (c1 c2 : ℤ) (v : Num4) :
    onlyAt p (APFPaper6.TwoWays.cmul c1 c2 v) = fun q => APFPaper6.TwoWays.cmul c1 c2 (onlyAt p v q) := by
  funext q
  by_cases h : q = p
  · simp [onlyAt, h]
  · simp [onlyAt, h, APFPaper6.TwoWays.cmul]

/-- The one world's quarter turn about another axis, on success, under the tube form at the origin. The second way
holds at the origin a number with parts A and B; the pair's mark is made there on the same side; the first way takes
the one world's four ticks from context 0 (along 1, 2, 0, 1) and lands at (1,0,1); the second way ticks once along an
axis through any links and is found ahead on the side with it. The first way is left at (1,0,1) with the parts
i(αA + βB) and i(βB - αA), up to a turn by the link: with A and B of one length, the square root of two times a turn
that is not a multiplication of the two parts. -/
theorem the_one_worlds_quarter_turn_about_another_axis (k2 : Fin 3) (l2 : V3 → ZMod 4) (v : Num4)
    (φ : V3 → Num4) :
    cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map
        APFOne.Mirror.OneStep.tick) (APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ true
          (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ))) ⟨1, 0, 1⟩ (ahead k2 ⟨0, 0, 0⟩)).1 =
      Complex.I ^ (l2 ⟨0, 0, 0⟩).val * (Complex.I * (cpart true v * cpart true (φ ⟨0, 0, 0⟩) +
        cpart false v * cpart false (φ ⟨0, 0, 0⟩))) ∧
    cpart true (APFSib.Links.tickSecondThrough k2 l2 (APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map
        APFOne.Mirror.OneStep.tick) (APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ true
          (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ))) ⟨1, 0, 1⟩ (ahead k2 ⟨0, 0, 0⟩)).2 =
      Complex.I ^ (l2 ⟨0, 0, 0⟩).val * (Complex.I * (cpart false v * cpart false (φ ⟨0, 0, 0⟩) -
        cpart true v * cpart true (φ ⟨0, 0, 0⟩))) := by
  set Φ := APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ true (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ)
  set G := APFPaper6.TwoWaysGrid.gainPair true (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩))
  have hG : Φ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ = G := by
    simp only [Φ, G, made_at, APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  have col1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' ⟨0, 0, 0⟩)).1) =
      onlyAt ⟨0, 0, 0⟩ (APFPaper6.TwoWays.cmul G.1.r G.1.x e1) := by
    funext p'
    by_cases h : p' = ⟨0, 0, 0⟩
    · subst h
      rw [hG]
      simp [onlyAt, G, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWays.cmul, e1]
    · simp [Φ, onlyAt, h, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ,
        APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  have col2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' ⟨0, 0, 0⟩)).2) =
      onlyAt ⟨0, 0, 0⟩ (APFPaper6.TwoWays.cmul G.2.y G.2.z e2) := by
    funext p'
    by_cases h : p' = ⟨0, 0, 0⟩
    · subst h
      rw [hG]
      simp [onlyAt, G, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWays.cmul, e2]
    · simp [Φ, onlyAt, h, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ,
        APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  obtain ⟨r1, r2⟩ := runFirst_columns APFOne.TubeForm.tubeFormLinks [1, 2, 0, 1] Φ ⟨1, 0, 1⟩ ⟨0, 0, 0⟩
  rw [col1, onlyAt_cmul, run_cmul] at r1
  beta_reduce at r1
  rw [four_ticks_from_e1] at r1
  rw [col2, onlyAt_cmul, run_cmul] at r2
  beta_reduce at r2
  rw [four_ticks_from_e2] at r2
  set R := APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick) Φ
  have hR : R ⟨1, 0, 1⟩ ⟨0, 0, 0⟩ = APFPaper6.TwoWaysGrid.swapJ
      (APFPaper6.TwoWays.cmul G.1.r G.1.x ⟨0, 1, 0, -1⟩, APFPaper6.TwoWays.cmul G.2.y G.2.z ⟨1, 0, 1, 0⟩) := by
    rw [← r1, ← r2, swapJ_swapJ]
  have gt : (⟨(G.1.r : ℝ), (G.1.x : ℝ)⟩ : ℂ) = cpart true v * cpart true (φ ⟨0, 0, 0⟩) := by
    rw [← pair_tt, ← (same_parts _).1]; rfl
  have gf : (⟨(G.2.y : ℝ), (G.2.z : ℝ)⟩ : ℂ) = cpart false v * cpart false (φ ⟨0, 0, 0⟩) := by
    rw [← pair_ff, ← (same_parts _).2.2.2]; rfl
  refine ⟨?_, ?_⟩
  · rw [(second_ahead k2 l2 R ⟨1, 0, 1⟩ ⟨0, 0, 0⟩).1, hR, swap1_true, swap1_false, cpart_cmul, cpart_cmul, gt, gf]
    have h1 : cpart true (⟨0, 1, 0, -1⟩ : Num4) = Complex.I := by apply Complex.ext <;> simp [cpart]
    have h2 : cpart true (⟨1, 0, 1, 0⟩ : Num4) = 1 := by apply Complex.ext <;> simp [cpart]
    rw [h1, h2]; ring
  · rw [(second_ahead k2 l2 R ⟨1, 0, 1⟩ ⟨0, 0, 0⟩).2, hR, swap2_true, swap2_false, cpart_cmul, cpart_cmul, gt, gf]
    have h1 : cpart false (⟨0, 1, 0, -1⟩ : Num4) = -Complex.I := by apply Complex.ext <;> simp [cpart]
    have h2 : cpart false (⟨1, 0, 1, 0⟩ : Num4) = 1 := by apply Complex.ext <;> simp [cpart]
    rw [h1, h2]
    ring

/-- The one world's irrational turn, under the tube form at the origin. The second way, known at (0,0,1) on the side
with the axis, takes the one world's thirteen ticks from context 1 (along 2, 0, 1, ...); the pair's mark is made at the
origin on the same side; the second way ticks once more along an axis through any links and is found ahead on the
side with it. The first way is left at the origin with its parts times 8 + 12i and times i(-8 + 12i), up to a turn by
the link: a turn about the sphere's third axis whose angle, by the theorem before, is no whole fraction of a turn. -/
theorem the_one_worlds_irrational_turn (k : Fin 3) (l : V3 → ZMod 4) (v : Num4) :
    cpart true (APFSib.Links.tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ true
        (APFOne.TubeJoint.runSecond APFOne.TubeForm.tubeFormLinks ([2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2].map APFOne.Mirror.OneStep.tick)
          (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) (onlyAt ⟨0, 0, 1⟩ e1)))) ⟨0, 0, 0⟩ (ahead k ⟨0, 0, 0⟩)).1 =
      Complex.I ^ (l ⟨0, 0, 0⟩).val * (cpart true v * (8 + 12 * Complex.I)) ∧
    cpart true (APFSib.Links.tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ true
        (APFOne.TubeJoint.runSecond APFOne.TubeForm.tubeFormLinks ([2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2].map APFOne.Mirror.OneStep.tick)
          (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) (onlyAt ⟨0, 0, 1⟩ e1)))) ⟨0, 0, 0⟩ (ahead k ⟨0, 0, 0⟩)).2 =
      Complex.I ^ (l ⟨0, 0, 0⟩).val * (Complex.I * (cpart false v * (-8 + 12 * Complex.I))) := by
  rw [runSecond_pairF]
  have h := the_turn_by_a_second_ways_number (fun _ => l) k ⟨0, 0, 0⟩ v
    (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2].map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 0, 1⟩ e1))
  rw [the_one_worlds_irrational_coin] at h
  have ct : cpart true (⟨8, 12, -8, 12⟩ : Num4) = 8 + 12 * Complex.I := by apply Complex.ext <;> simp [cpart]
  have cf : cpart false (⟨8, 12, -8, 12⟩ : Num4) = -8 + 12 * Complex.I := by apply Complex.ext <;> simp [cpart]
  rw [ct, cf] at h
  exact ⟨h.1.1, h.1.2⟩

end APFSib.OneWorldWords

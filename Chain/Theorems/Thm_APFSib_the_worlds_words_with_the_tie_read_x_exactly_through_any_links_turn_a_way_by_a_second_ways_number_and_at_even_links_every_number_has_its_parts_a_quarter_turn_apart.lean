/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_the_worlds_words_with_the_tie_read_x_exactly_through_any_links_turn_a_way_by_a_second_ways_number_and_at_even_links_every_number_has_its_parts_a_quarter_turn_apart
title: The world's words with the tie, on two ways. Through any links: the making of the pair's mark with the second way at both parts one, then a tick of each way, reads the first way's x exactly; the making with the second way at any number, then a tick of the second way, multiplies the first way's two parts by the second's; two ticks of the first way bring its number back turned by [[i, 1], [1, i]], and on failure leave it on the second way; a word of the second way run on the joint leaves the first way as it was. Under the tube form, two words leave the coins 2 + i, 1 + 2i and 1, i, and the first never comes back to a quarter turn. Where every link is even, every number a word leaves from a unit number has its parts a quarter turn apart up to length
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 22:31 Pacific: "You can derive all three"; 22:38: "Let's do this
 first", read as: type this seat's 22:36 derivation before this seat reads the builder's revision diff. The tied grid's
 fragments (Def_APFPaper6_TheTieAsAWord: mkPair acting by madePairF), kept in the quarter-turn one world with its ticks
 through links (tickFirstThrough, tickSecondThrough); Def_APFPaper6_TheMarkOfThePair (gainPair, madePairF);
 Def_APFOne_TheJointUnderTheTubeForm… (runSecond); the bridge's tick lemmas (cpart_tick_true, cpart_tick_false); the
 mirror's record (runThrough_mirror); this seat's files on invisible patterns and on the far corner. This seat's
 NOTEs of 22:24 and 22:36, whose computations these theorems type.
status: Theorems about the world's words as filed, through any links unless the tube form is named. Nothing is
 derived from the inputs. Nothing here says that the bridge of row 112 reads these words: that is the reading of
 this seat's NOTE of 22:36, not typed.
statement: in words. Write α and β for the first way's parts, with the axis and against it.
 1. (the_x_reading, from x_same_AA to x_opp_BB) The second way held at p at the number with both parts one, the pair's
    mark made at p, one tick of each way along an axis, through any links: the four outcomes where the ways land on
    different sides of p after the same side is made, or on one side after opposite sides are made, weigh four times
    the squared length of α + β; the other four, four times that of α - β; together, eight times the number's weight.
    So the grouped effects are (1 + X)/2 and (1 - X)/2.
 2. (the_turn_by_a_second_ways_number) The second way holding at p a number with parts A and B, the pair's mark made,
    one tick of the second way: the first way is left at p with αA and ±iβB (same side), or ±iαB and βA (opposite
    sides), up to a turn by the link.
 3. (tickSecond_pairF, runSecond_pairF) A word of ticks of the second way, run on the joint as the world runs it,
    leaves the first way's field as it was and the second way's field run through the links.
 4. (two_ticks_back, the_quarter_turn_about_another_axis, on_failure_the_number_is_on_the_second_way) Two ticks of
    the first way along an axis from a joint where it is at p alone bring it back turned by [[i, 1], [1, i]]. After the
    pair's mark and a tick of the second way, found ahead, the first way is left with i(αA + βB) and αA - βB (same
    side), or βA - αB and i(αB + βA) (opposite sides). Found two places ahead instead, it leaves the second way with
    αA and iβB, or iβA and αB, up to turns by the links.
 5. (the_coin_of_an_irrational_turn, the_coin_of_a_quarter_turn) Under the tube form, from (1,0,0): the word
    [1,1,0,1,1] from the unit number against the axis leaves at the origin 2 + i and 1 + 2i; the word [0,1,1] from the
    unit number with the axis leaves 1 and i.
 6. (the_irrational_turn_never_comes_back) For every positive n and every m, (1 + 2i)^n is not i^m (2 + i)^n, nor the
    other way about: read modulo five with i as two, 1 + 2i is nought and 2 + i is four.
 7. (at_even_links_every_number_a_word_leaves_has_its_parts_a_quarter_turn_apart, quarter_turn_of_equal_length,
    e1_mirror, e2_mirror) Where the links turned over are the links themselves, every number any list leaves at a place
    from a unit number held at a place has star of its part with the axis times its part against of real part nought;
    so two such parts of one length, not nought, are a quarter turn apart.
 8. (the_worlds_making_of_the_pairs_mark_acts_by_madePairF) The world's making of the pair's mark leaves madePairF.
note: Not typed here: the one way at a place read by families of the world's words, as a fragment, and its items
 (i) to (iv); and the limit, which needs a density argument (two turns by an angle that is no whole fraction of a
 turn, about two axes). 1 says the grouped effects are (1 ± X)/2 by their weights on every number; the matrices
 are not written as effOf here.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_through_any_links_every_word_of_ticks_leaves_weight_two_at_its_far_corner_from_both_numbers_of_the_mirror_pair_so_no_word_of_ticks_cages_and_the_corner_reads_them_alike
import Definitions.Def_APFPaper6_TheMarkOfThePair
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Definitions.Def_APFPaper6_TheTieAsAWord
import Definitions.Def_APFOne_TheJointUnderTheTubeFormTheMatricesOfEachClassTheWordsOfBothWaysAtAnyPlaceAndTheWeightsTheyLeave
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.WorldsWords
open APFBridge

theorem ahead_behind_self (k : Fin 3) (c : V3) : ahead k (behind k c) = c := by
  fin_cases k <;> simp [ahead, behind]

theorem swap1_true (J : APFPaper6.TwoWays.Joint2) : cpart true (APFPaper6.TwoWaysGrid.swapJ J).1 = cpart true J.1 := rfl
theorem swap1_false (J : APFPaper6.TwoWays.Joint2) : cpart false (APFPaper6.TwoWaysGrid.swapJ J).1 = cpart true J.2 := rfl
theorem swap2_true (J : APFPaper6.TwoWays.Joint2) : cpart true (APFPaper6.TwoWaysGrid.swapJ J).2 = cpart false J.1 := rfl
theorem swap2_false (J : APFPaper6.TwoWays.Joint2) : cpart false (APFPaper6.TwoWaysGrid.swapJ J).2 = cpart false J.2 := rfl

/-- The first way's tick through links, read where the second way is: at the place ahead, the first way's part with
the axis is the relayed parts it held behind, turned by the link. -/
theorem first_ahead (k : Fin 3) (lnk : V3 → ZMod 4) (Φ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    cpart true (APFSib.Links.tickFirstThrough k lnk Φ (ahead k p) q).1 =
      Complex.I ^ (lnk p).val * (cpart true (Φ p q).1 + Complex.I * cpart true (Φ p q).2) ∧
    cpart false (APFSib.Links.tickFirstThrough k lnk Φ (ahead k p) q).1 =
      Complex.I ^ (lnk p).val * (cpart false (Φ p q).1 + Complex.I * cpart false (Φ p q).2) := by
  unfold APFSib.Links.tickFirstThrough
  refine ⟨?_, ?_⟩
  · rw [swap1_true, cpart_tick_true, NoCage.behind_ahead_self, swap1_true, swap1_false]
  · rw [swap1_false, cpart_tick_true, NoCage.behind_ahead_self, swap2_true, swap2_false]

/-- At the place behind, the first way's part against the axis. -/
theorem first_behind (k : Fin 3) (lnk : V3 → ZMod 4) (Φ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    cpart true (APFSib.Links.tickFirstThrough k lnk Φ (behind k p) q).2 =
      Complex.I ^ (-(lnk (behind k p))).val * (cpart true (Φ p q).1 - Complex.I * cpart true (Φ p q).2) ∧
    cpart false (APFSib.Links.tickFirstThrough k lnk Φ (behind k p) q).2 =
      Complex.I ^ (-(lnk (behind k p))).val * (cpart false (Φ p q).1 - Complex.I * cpart false (Φ p q).2) := by
  unfold APFSib.Links.tickFirstThrough
  refine ⟨?_, ?_⟩
  · rw [swap2_true, cpart_tick_false, ahead_behind_self, swap1_true, swap1_false]
  · rw [swap2_false, cpart_tick_false, ahead_behind_self, swap2_true, swap2_false]

/-- The second way's tick through links: at the place ahead, its part with the axis. -/
theorem second_ahead (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    cpart true (APFSib.Links.tickSecondThrough k lnk Ψ p (ahead k q)).1 =
      Complex.I ^ (lnk q).val * (cpart true (Ψ p q).1 + Complex.I * cpart false (Ψ p q).1) ∧
    cpart true (APFSib.Links.tickSecondThrough k lnk Ψ p (ahead k q)).2 =
      Complex.I ^ (lnk q).val * (cpart true (Ψ p q).2 + Complex.I * cpart false (Ψ p q).2) := by
  unfold APFSib.Links.tickSecondThrough
  exact ⟨by rw [cpart_tick_true, NoCage.behind_ahead_self], by rw [cpart_tick_true, NoCage.behind_ahead_self]⟩

/-- At the place behind, its part against the axis. -/
theorem second_behind (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    cpart false (APFSib.Links.tickSecondThrough k lnk Ψ p (behind k q)).1 =
      Complex.I ^ (-(lnk (behind k q))).val * (cpart true (Ψ p q).1 - Complex.I * cpart false (Ψ p q).1) ∧
    cpart false (APFSib.Links.tickSecondThrough k lnk Ψ p (behind k q)).2 =
      Complex.I ^ (-(lnk (behind k q))).val * (cpart true (Ψ p q).2 - Complex.I * cpart false (Ψ p q).2) := by
  unfold APFSib.Links.tickSecondThrough
  exact ⟨by rw [cpart_tick_false, ahead_behind_self], by rw [cpart_tick_false, ahead_behind_self]⟩

theorem cpart_cmul (s : Bool) (c1 c2 : ℤ) (b : Num4) :
    cpart s (APFPaper6.TwoWays.cmul c1 c2 b) = (⟨c1, c2⟩ : ℂ) * cpart s b := by
  cases s <;> apply Complex.ext <;> simp [cpart, APFPaper6.TwoWays.cmul]

theorem pair_tt (v w : Num4) : cpart true (APFPaper6.TwoWays.pairOf v w).1 = cpart true v * cpart true w := by
  rw [APFPaper6.TwoWays.pairOf, cpart_cmul]; rfl
theorem pair_tf (v w : Num4) : cpart false (APFPaper6.TwoWays.pairOf v w).1 = cpart true v * cpart false w := by
  rw [APFPaper6.TwoWays.pairOf, cpart_cmul]; rfl
theorem pair_ft (v w : Num4) : cpart true (APFPaper6.TwoWays.pairOf v w).2 = cpart false v * cpart true w := by
  rw [APFPaper6.TwoWays.pairOf, cpart_cmul]; rfl
theorem pair_ff (v w : Num4) : cpart false (APFPaper6.TwoWays.pairOf v w).2 = cpart false v * cpart false w := by
  rw [APFPaper6.TwoWays.pairOf, cpart_cmul]; rfl

theorem made_at (p : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madePairF p u Ψ p p = APFPaper6.TwoWaysGrid.gainPair u (Ψ p p) := by
  simp [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ]

theorem c_zero' : (⟨0, 0⟩ : ℂ) = 0 := Complex.ext rfl rfl

/-- What the making of the pair's mark keeps, on the same side: the parts where both ways are with, and where both
are against. -/
theorem same_parts (J : APFPaper6.TwoWays.Joint2) :
    cpart true (APFPaper6.TwoWaysGrid.gainPair true J).1 = cpart true J.1 ∧
    cpart false (APFPaper6.TwoWaysGrid.gainPair true J).1 = 0 ∧
    cpart true (APFPaper6.TwoWaysGrid.gainPair true J).2 = 0 ∧
    cpart false (APFPaper6.TwoWaysGrid.gainPair true J).2 = cpart false J.2 := by
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> simp [APFPaper6.TwoWaysGrid.gainPair, cpart, c_zero']

/-- On opposite sides: the parts where one way is with and the other against. -/
theorem opp_parts (J : APFPaper6.TwoWays.Joint2) :
    cpart true (APFPaper6.TwoWaysGrid.gainPair false J).1 = 0 ∧
    cpart false (APFPaper6.TwoWaysGrid.gainPair false J).1 = cpart false J.1 ∧
    cpart true (APFPaper6.TwoWaysGrid.gainPair false J).2 = cpart true J.2 ∧
    cpart false (APFPaper6.TwoWaysGrid.gainPair false J).2 = 0 := by
  refine ⟨?_, rfl, rfl, ?_⟩ <;> simp [APFPaper6.TwoWaysGrid.gainPair, cpart, c_zero']

theorem normSq_turns (a b : ℕ) (z : ℂ) : Complex.normSq (Complex.I ^ a * (Complex.I ^ b * z)) = Complex.normSq z := by
  rw [map_mul, map_mul, map_pow, map_pow, Complex.normSq_I, one_pow, one_pow, one_mul, one_mul]

theorem e11_true : cpart true (⟨1, 0, 1, 0⟩ : Num4) = 1 := by apply Complex.ext <;> simp [cpart]
theorem e11_false : cpart false (⟨1, 0, 1, 0⟩ : Num4) = 1 := by apply Complex.ext <;> simp [cpart]

/-- The x-reading, one corner: the pair's mark made on the same side at p, the second way held there at the number with
both parts one, then one tick of each way along an axis through any links. With both ways ahead, the weight is the
squared length of the first way's two parts' difference. -/
theorem x_same_AA (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k p) (ahead k p)).1) = Complex.normSq (cpart true v - cpart false v) := by
  rw [(second_ahead k (L k) _ (ahead k p) p).1, (first_ahead k (L k) _ p p).1, (first_ahead k (L k) _ p p).2,
    made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tt, pair_ff, e11_true, e11_false]
  have e : Complex.I ^ (L k p).val * (Complex.I ^ (L k p).val * (cpart true v * 1 + Complex.I * 0) +
      Complex.I * (Complex.I ^ (L k p).val * (0 + Complex.I * (cpart false v * 1)))) =
      Complex.I ^ (L k p).val * (Complex.I ^ (L k p).val * (cpart true v - cpart false v)) := by
    linear_combination (Complex.I ^ (L k p).val * Complex.I ^ (L k p).val * cpart false v) * Complex.I_mul_I
  rw [e, normSq_turns]

theorem normSq_I_pow_mul (n : ℕ) (z : ℂ) : Complex.normSq (Complex.I ^ n * z) = Complex.normSq z := by
  rw [map_mul, map_pow, Complex.normSq_I, one_pow, one_mul]

/-- Same side, the first way ahead and the second behind: the squared length of the sum. -/
theorem x_same_AB (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k p) (behind k p)).1) = Complex.normSq (cpart true v + cpart false v) := by
  rw [(second_behind k (L k) _ (ahead k p) p).1, (first_ahead k (L k) _ p p).1, (first_ahead k (L k) _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tt, pair_ff, e11_true, e11_false]
  have e : Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ (L k p).val * (cpart true v * 1 + Complex.I * 0) - Complex.I * (Complex.I ^ (L k p).val * (0 + Complex.I * (cpart false v * 1)))) =
      Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ (L k p).val * (Complex.I ^ 0 * (cpart true v + cpart false v))) := by
    linear_combination (-(Complex.I ^ (-(L k (behind k p))).val * Complex.I ^ (L k p).val * cpart false v)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Same side, the first way behind and the second ahead: the squared length of the sum. -/
theorem x_same_BA (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k p) (ahead k p)).2) = Complex.normSq (cpart true v + cpart false v) := by
  rw [(second_ahead k (L k) _ (behind k p) p).2, (first_behind k (L k) _ p p).1, (first_behind k (L k) _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tt, pair_ff, e11_true, e11_false]
  have e : Complex.I ^ (L k p).val * (Complex.I ^ (-(L k (behind k p))).val * (cpart true v * 1 - Complex.I * 0) + Complex.I * (Complex.I ^ (-(L k (behind k p))).val * (0 - Complex.I * (cpart false v * 1)))) =
      Complex.I ^ (L k p).val * (Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ 0 * (cpart true v + cpart false v))) := by
    linear_combination (-(Complex.I ^ (L k p).val * Complex.I ^ (-(L k (behind k p))).val * cpart false v)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Same side, both behind: the squared length of the difference. -/
theorem x_same_BB (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k p) (behind k p)).2) = Complex.normSq (cpart true v - cpart false v) := by
  rw [(second_behind k (L k) _ (behind k p) p).2, (first_behind k (L k) _ p p).1, (first_behind k (L k) _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tt, pair_ff, e11_true, e11_false]
  have e : Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ (-(L k (behind k p))).val * (cpart true v * 1 - Complex.I * 0) - Complex.I * (Complex.I ^ (-(L k (behind k p))).val * (0 - Complex.I * (cpart false v * 1)))) =
      Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ 0 * (cpart true v - cpart false v))) := by
    linear_combination ((Complex.I ^ (-(L k (behind k p))).val * Complex.I ^ (-(L k (behind k p))).val * cpart false v)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Opposite sides, both ahead: the squared length of the sum. -/
theorem x_opp_AA (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k p) (ahead k p)).1) = Complex.normSq (cpart true v + cpart false v) := by
  rw [(second_ahead k (L k) _ (ahead k p) p).1, (first_ahead k (L k) _ p p).1, (first_ahead k (L k) _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tf, pair_ft, e11_true, e11_false]
  have e : Complex.I ^ (L k p).val * (Complex.I ^ (L k p).val * (0 + Complex.I * (cpart false v * 1)) + Complex.I * (Complex.I ^ (L k p).val * (cpart true v * 1 + Complex.I * 0))) =
      Complex.I ^ (L k p).val * (Complex.I ^ (L k p).val * (Complex.I ^ 1 * (cpart true v + cpart false v))) := by
    linear_combination (0) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Opposite sides, the first way ahead and the second behind: the squared length of the difference. -/
theorem x_opp_AB (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k p) (behind k p)).1) = Complex.normSq (cpart true v - cpart false v) := by
  rw [(second_behind k (L k) _ (ahead k p) p).1, (first_ahead k (L k) _ p p).1, (first_ahead k (L k) _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tf, pair_ft, e11_true, e11_false]
  have e : Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ (L k p).val * (0 + Complex.I * (cpart false v * 1)) - Complex.I * (Complex.I ^ (L k p).val * (cpart true v * 1 + Complex.I * 0))) =
      Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ (L k p).val * (Complex.I ^ 3 * (cpart true v - cpart false v))) := by
    linear_combination (-(Complex.I ^ (-(L k (behind k p))).val * Complex.I ^ (L k p).val * (cpart true v - cpart false v) * Complex.I)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Opposite sides, the first way behind and the second ahead: the squared length of the difference. -/
theorem x_opp_BA (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k p) (ahead k p)).2) = Complex.normSq (cpart true v - cpart false v) := by
  rw [(second_ahead k (L k) _ (behind k p) p).2, (first_behind k (L k) _ p p).1, (first_behind k (L k) _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tf, pair_ft, e11_true, e11_false]
  have e : Complex.I ^ (L k p).val * (Complex.I ^ (-(L k (behind k p))).val * (0 - Complex.I * (cpart false v * 1)) + Complex.I * (Complex.I ^ (-(L k (behind k p))).val * (cpart true v * 1 - Complex.I * 0))) =
      Complex.I ^ (L k p).val * (Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ 1 * (cpart true v - cpart false v))) := by
    linear_combination (0) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- Opposite sides, both behind: the squared length of the sum. -/
theorem x_opp_BB (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k p) (behind k p)).2) = Complex.normSq (cpart true v + cpart false v) := by
  rw [(second_behind k (L k) _ (behind k p) p).2, (first_behind k (L k) _ p p).1, (first_behind k (L k) _ p p).2, made_at]
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v ⟨1, 0, 1, 0⟩)
  rw [h1, h2, h3, h4, pair_tf, pair_ft, e11_true, e11_false]
  have e : Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ (-(L k (behind k p))).val * (0 - Complex.I * (cpart false v * 1)) - Complex.I * (Complex.I ^ (-(L k (behind k p))).val * (cpart true v * 1 - Complex.I * 0))) =
      Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ (-(L k (behind k p))).val * (Complex.I ^ 3 * (cpart true v + cpart false v))) := by
    linear_combination (-(Complex.I ^ (-(L k (behind k p))).val * Complex.I ^ (-(L k (behind k p))).val * (cpart true v + cpart false v) * Complex.I)) * Complex.I_mul_I
  rw [e, normSq_turns, normSq_I_pow_mul]

/-- The x-reading assembled: the sum, the first way and the second on different sides of p after the pair's mark made
on the same side, or on one side after it is made on opposite sides; the difference, the other four. The first group
weighs four times the squared length of the first way's two parts' sum, the second four times that of their
difference, and together they carry eight times the number's weight: the effects are (1 + X)/2 and (1 - X)/2. -/
theorem the_x_reading (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4) :
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k p) (behind k p)).1) +
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k p) (ahead k p)).2) +
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k p) (ahead k p)).1) +
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k p) (behind k p)).2) = 4 * Complex.normSq (cpart true v + cpart false v) ∧
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k p) (ahead k p)).1) +
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k p) (behind k p)).2) +
    Complex.normSq (cpart false (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (ahead k p) (behind k p)).1) +
    Complex.normSq (cpart true (APFSib.Links.tickSecondThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
      (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p ⟨1, 0, 1, 0⟩))))
      (behind k p) (ahead k p)).2) = 4 * Complex.normSq (cpart true v - cpart false v) ∧
    4 * Complex.normSq (cpart true v + cpart false v) + 4 * Complex.normSq (cpart true v - cpart false v) =
      8 * (Complex.normSq (cpart true v) + Complex.normSq (cpart false v)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [x_same_AB, x_same_BA, x_opp_AA, x_opp_BB]; ring
  · rw [x_same_AA, x_same_BB, x_opp_AB, x_opp_BA]; ring
  · rw [Complex.normSq_add, Complex.normSq_sub]; ring

/-- Where the links turned over are the links themselves (every link nought or a half turn), every number a word
leaves at a place, from a number held at one place whose mirror is a quarter turn of it (as with either unit
number), has its two parts a quarter turn apart up to length: star of the part with the axis times the part against
has real part nought. -/
theorem at_even_links_every_number_a_word_leaves_has_its_parts_a_quarter_turn_apart (L : APFOne.Quarter.LinksQ)
    (hL : APFOne.Mirror.negLinks L = L) (l : List APFOne.Mirror.OneStep) (p q : V3) (v : Num4) (c : ZMod 4)
    (hv : APFOne.Mirror.mirrorNum v = iPow c v) :
    (star (cpart true (APFOne.Mirror.runThrough L l (onlyAt p v) q)) *
      cpart false (APFOne.Mirror.runThrough L l (onlyAt p v) q)).re = 0 := by
  have e := APFOne.Mirror.runThrough_mirror L l 0 (onlyAt p v)
  rw [hL, APFSib.Invisible.mirror_onlyAt, hv, APFSib.Invisible.onlyAt_iPow, APFSib.Invisible.run_common_turn,
    APFSib.Invisible.onlyAt_iPow, APFSib.Invisible.run_common_turn] at e
  have e2 := congrFun e q
  simp only [turnAtEach, APFOne.Mirror.mirror] at e2
  have h1 := congrArg (cpart true) e2
  have h2 := congrArg (cpart false) e2
  rw [APFSib.Invisible.cpart_iPow, APFSib.Invisible.cpart_iPow, APFSib.Invisible.cpart_iPow,
    APFSib.Invisible.cpart_mirrorNum_true] at h1
  rw [APFSib.Invisible.cpart_iPow, APFSib.Invisible.cpart_iPow, APFSib.Invisible.cpart_iPow,
    APFSib.Invisible.cpart_mirrorNum_false] at h2
  set A := cpart true (APFOne.Mirror.runThrough L l (onlyAt p v) q)
  set B := cpart false (APFOne.Mirror.runThrough L l (onlyAt p v) q)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Complex.I ^ (((0 : ZMod 4) + ((p.x + p.y + p.z : ℤ) : ZMod 4))).val *
      Complex.I ^ c.val := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = Complex.I ^ ((0 + APFOne.Mirror.shiftOf l) + ((q.x + q.y + q.z : ℤ) : ZMod 4)).val :=
    ⟨_, rfl⟩
  have E1 : w * A = u * star A := by rw [hw, hu, mul_assoc]; exact h1
  have E2 : w * B = -(u * star B) := by rw [hw, hu, mul_assoc, h2]; ring
  have E1' : star w * star A = star u * A := by
    have := congrArg star E1
    rw [star_mul, star_mul, star_star] at this
    linear_combination this
  have Hw : star w * w = 1 := by
    rw [hw, star_mul]
    have ha := APFSib.Invisible.star_I_pow_mul (((0 : ZMod 4) + ((p.x + p.y + p.z : ℤ) : ZMod 4))).val
    have hc := APFSib.Invisible.star_I_pow_mul c.val
    linear_combination (star (Complex.I ^ c.val) * Complex.I ^ c.val) * ha + hc
  have Hu : star u * u = 1 := by rw [hu]; exact APFSib.Invisible.star_I_pow_mul _
  have key : star A * B + A * star B = 0 := by
    linear_combination (w * B) * E1' + (star u * A) * E2 - (star A * B) * Hw - (A * star B) * Hu
  have hre := congrArg Complex.re key
  rw [Complex.add_re, Complex.zero_re] at hre
  have hc : (A * star B).re = (star A * B).re := by
    rw [show A * star B = star (star A * B) by rw [star_mul, star_star, mul_comm], Complex.star_def,
      Complex.conj_re]
  linarith

/-- Two complex numbers of one length, not nought, with star of the first times the second of real part nought, are a
quarter turn apart. -/
theorem quarter_turn_of_equal_length (A B : ℂ) (h : (star A * B).re = 0) (hn : Complex.normSq A = Complex.normSq B)
    (h0 : A ≠ 0) : B = Complex.I * A ∨ B = -(Complex.I * A) := by
  set t := (star A * B).im
  have hz : star A * B = Complex.I * t := by
    apply Complex.ext
    · rw [h]; simp
    · simp [t]
  have hsq : t ^ 2 = Complex.normSq A ^ 2 := by
    have e1 : Complex.normSq (star A * B) = Complex.normSq A ^ 2 := by
      rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, ← hn]; ring
    rw [hz, Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal] at e1
    nlinarith [e1]
  have hpos : 0 < Complex.normSq A := Complex.normSq_pos.mpr h0
  have hnc : (Complex.normSq A : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hAB : (Complex.normSq A : ℂ) * B = A * (star A * B) := by
    rw [← mul_assoc, Complex.star_def, Complex.mul_conj]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · left
    apply mul_left_cancel₀ hnc
    rw [hAB, hz, h1]
    ring
  · right
    apply mul_left_cancel₀ hnc
    rw [hAB, hz, h1]
    push_cast
    ring

/-- The turn by a second way's number. The second way holds at p the number with parts A and B; the pair's mark is
made at p; the second way ticks once along an axis through any links. Where the second way is then found, ahead on
the side with the axis or behind on the side against, the first way is left at p with its parts multiplied: on the
same side by A and by plus or minus i B, on opposite sides by plus or minus i B and by A, each up to a turn by the
link. -/
theorem the_turn_by_a_second_ways_number (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4)
    (φ : V3 → Num4) :
    (cpart true (APFSib.Links.tickSecondThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)) p (ahead k p)).1 =
      Complex.I ^ (L k p).val * (cpart true v * cpart true (φ p)) ∧
     cpart true (APFSib.Links.tickSecondThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)) p (ahead k p)).2 =
      Complex.I ^ (L k p).val * (Complex.I * (cpart false v * cpart false (φ p)))) ∧
    (cpart false (APFSib.Links.tickSecondThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)) p (behind k p)).1 =
      Complex.I ^ (-(L k (behind k p))).val * (cpart true v * cpart true (φ p)) ∧
     cpart false (APFSib.Links.tickSecondThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)) p (behind k p)).2 =
      Complex.I ^ (-(L k (behind k p))).val * (-(Complex.I * (cpart false v * cpart false (φ p))))) ∧
    (cpart true (APFSib.Links.tickSecondThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)) p (ahead k p)).1 =
      Complex.I ^ (L k p).val * (Complex.I * (cpart true v * cpart false (φ p))) ∧
     cpart true (APFSib.Links.tickSecondThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)) p (ahead k p)).2 =
      Complex.I ^ (L k p).val * (cpart false v * cpart true (φ p))) ∧
    (cpart false (APFSib.Links.tickSecondThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)) p (behind k p)).1 =
      Complex.I ^ (-(L k (behind k p))).val * (-(Complex.I * (cpart true v * cpart false (φ p)))) ∧
     cpart false (APFSib.Links.tickSecondThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)) p (behind k p)).2 =
      Complex.I ^ (-(L k (behind k p))).val * (cpart false v * cpart true (φ p))) := by
  obtain ⟨s1, s2, s3, s4⟩ := same_parts (APFPaper6.TwoWays.pairOf v (φ p))
  obtain ⟨o1, o2, o3, o4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v (φ p))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals first
    | rw [(second_ahead k (L k) _ p p).1]
    | rw [(second_ahead k (L k) _ p p).2]
    | rw [(second_behind k (L k) _ p p).1]
    | rw [(second_behind k (L k) _ p p).2]
  all_goals rw [made_at]; simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  · rw [s1, s2, pair_tt]; ring
  · rw [s3, s4, pair_ff]; ring
  · rw [s1, s2, pair_tt]; ring
  · rw [s3, s4, pair_ff]; ring
  · rw [o1, o2, pair_tf]; ring
  · rw [o3, o4, pair_ft]; ring
  · rw [o1, o2, pair_tf]; ring
  · rw [o3, o4, pair_ft]; ring

theorem num4_of_cpart (X Y : Num4) (h1 : cpart true X = cpart true Y) (h2 : cpart false X = cpart false Y) :
    X = Y := by
  obtain ⟨a, b, c, d⟩ := X
  obtain ⟨a', b', c', d'⟩ := Y
  simp only [cpart, Complex.mk.injEq, Int.cast_inj] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  rfl

/-- A tick of the second way on the pair of two fields is the pair of the first field and the second field ticked. -/
theorem tickSecond_pairF (k : Fin 3) (lnk : V3 → ZMod 4) (ψ φ : V3 → Num4) :
    APFSib.Links.tickSecondThrough k lnk (APFPaper6.TwoWaysGrid.pairF ψ φ) =
      APFPaper6.TwoWaysGrid.pairF ψ (tickThrough k lnk φ) := by
  funext p q
  refine Prod.ext (num4_of_cpart _ _ ?_ ?_) (num4_of_cpart _ _ ?_ ?_)
  all_goals simp only [APFSib.Links.tickSecondThrough, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf]
  all_goals first | rw [cpart_tick_true, cpart_cmul, cpart_cmul, cpart_cmul, cpart_tick_true] |
    rw [cpart_tick_false, cpart_cmul, cpart_cmul, cpart_cmul, cpart_tick_false]
  all_goals ring

/-- So a word of ticks of the second way, run on the joint as the world runs it, leaves the first way's field as it
was and the second way's field run through the links. -/
theorem runSecond_pairF (L : APFOne.Quarter.LinksQ) : ∀ (ks : List (Fin 3)) (ψ φ : V3 → Num4),
    APFOne.TubeJoint.runSecond L (ks.map APFOne.Mirror.OneStep.tick) (APFPaper6.TwoWaysGrid.pairF ψ φ) =
      APFPaper6.TwoWaysGrid.pairF ψ (APFOne.Mirror.runThrough L (ks.map APFOne.Mirror.OneStep.tick) φ)
  | [], _, _ => rfl
  | k :: ks, ψ, φ => by
    simp only [List.map_cons, APFOne.TubeJoint.runSecond, APFOne.Mirror.runThrough]
    rw [tickSecond_pairF]
    exact runSecond_pairF L ks ψ (tickThrough k (L k) φ)

theorem v1 : (1 : ZMod 4).val = 1 := rfl

/-- Under the tube form, from the unit number against the axis held at (1,0,0), the word of ticks along the second
axis, the second, the first, the second and the second leaves at the origin the number with parts 2 + i and 1 + 2i. -/
theorem the_coin_of_an_irrational_turn :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 1, 0, 1, 1].map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, 0, 0⟩ e2) ⟨0, 0, 0⟩ =
      ⟨2, 1, 1, 2⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, iTurn, turnInPlace, qmul, e2]

/-- From the unit number with the axis held at (1,0,0), the word along the first, the second and the second axis
leaves at the origin the number with parts 1 and i. -/
theorem the_coin_of_a_quarter_turn :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([0, 1, 1].map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, 0, 0⟩ e1) ⟨0, 0, 0⟩ =
      ⟨1, 0, 0, 1⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, e1]

/-- Gaussian whole numbers read modulo five, i read as two. -/
theorem mod_five_hom_x : (Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩ : GaussianInt →+* ZMod 5) ⟨1, 2⟩ = 0 := by
  rw [Zsqrtd.lift_apply_apply]; decide
theorem mod_five_hom_y : (Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩ : GaussianInt →+* ZMod 5) ⟨2, 1⟩ = 4 := by
  rw [Zsqrtd.lift_apply_apply]; decide
theorem mod_five_hom_j : (Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩ : GaussianInt →+* ZMod 5) ⟨0, 1⟩ = 2 := by
  rw [Zsqrtd.lift_apply_apply]; decide

theorem toC_x : GaussianInt.toComplex ⟨1, 2⟩ = 1 + 2 * Complex.I := by
  apply Complex.ext <;> simp [GaussianInt.toComplex_def₂]
theorem toC_y : GaussianInt.toComplex ⟨2, 1⟩ = 2 + Complex.I := by
  apply Complex.ext <;> simp [GaussianInt.toComplex_def₂]
theorem toC_j : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
  apply Complex.ext <;> simp [GaussianInt.toComplex_def₂]

/-- The turn by the coin of 2 + i and 1 + 2i never comes back to a quarter turn: for every positive count n and every
m, the n-th power of 1 + 2i is not i to the m times the n-th power of 2 + i, nor the other way about. So its angle is
no whole fraction of a turn. -/
theorem the_irrational_turn_never_comes_back (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (1 + 2 * Complex.I) ^ n ≠ Complex.I ^ m * (2 + Complex.I) ^ n ∧
    (2 + Complex.I) ^ n ≠ Complex.I ^ m * (1 + 2 * Complex.I) ^ n := by
  set f : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩
  have : Fact (1 < 5) := ⟨by decide⟩
  have u2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  have u4 : IsUnit (4 : ZMod 5) := ⟨⟨4, 4, by decide, by decide⟩, rfl⟩
  have hz : (0 : ZMod 5) ^ n = 0 := zero_pow hn.ne'
  constructor
  · intro h
    rw [← toC_x, ← toC_y, ← toC_j, ← map_pow, ← map_pow, ← map_pow, ← map_mul] at h
    have h' := congrArg f (GaussianInt.toComplex_injective h)
    rw [map_pow, map_mul, map_pow, map_pow, mod_five_hom_x, mod_five_hom_y, mod_five_hom_j, hz] at h'
    exact ((u2.pow m).mul (u4.pow n)).ne_zero h'.symm
  · intro h
    rw [← toC_x, ← toC_y, ← toC_j, ← map_pow, ← map_pow, ← map_pow, ← map_mul] at h
    have h' := congrArg f (GaussianInt.toComplex_injective h)
    rw [map_pow, map_mul, map_pow, map_pow, mod_five_hom_x, mod_five_hom_y, mod_five_hom_j, hz, mul_zero] at h'
    exact (u4.pow n).ne_zero h'

/-- The first way's tick at any place: its part with the axis is read from the place behind. -/
theorem first_with (k : Fin 3) (lnk : V3 → ZMod 4) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart true (APFSib.Links.tickFirstThrough k lnk Φ r q).1 = Complex.I ^ (lnk (behind k r)).val *
      (cpart true (Φ (behind k r) q).1 + Complex.I * cpart true (Φ (behind k r) q).2) ∧
    cpart false (APFSib.Links.tickFirstThrough k lnk Φ r q).1 = Complex.I ^ (lnk (behind k r)).val *
      (cpart false (Φ (behind k r) q).1 + Complex.I * cpart false (Φ (behind k r) q).2) := by
  unfold APFSib.Links.tickFirstThrough
  exact ⟨by rw [swap1_true, cpart_tick_true, swap1_true, swap1_false],
    by rw [swap1_false, cpart_tick_true, swap2_true, swap2_false]⟩

/-- Its part against the axis is read from the place ahead. -/
theorem first_against (k : Fin 3) (lnk : V3 → ZMod 4) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart true (APFSib.Links.tickFirstThrough k lnk Φ r q).2 = Complex.I ^ (-(lnk r)).val *
      (cpart true (Φ (ahead k r) q).1 - Complex.I * cpart true (Φ (ahead k r) q).2) ∧
    cpart false (APFSib.Links.tickFirstThrough k lnk Φ r q).2 = Complex.I ^ (-(lnk r)).val *
      (cpart false (Φ (ahead k r) q).1 - Complex.I * cpart false (Φ (ahead k r) q).2) := by
  unfold APFSib.Links.tickFirstThrough
  exact ⟨by rw [swap2_true, cpart_tick_false, swap1_true, swap1_false],
    by rw [swap2_false, cpart_tick_false, swap2_true, swap2_false]⟩

theorem I_pow_neg (n : ZMod 4) : Complex.I ^ n.val * Complex.I ^ (-n).val = 1 := by
  fin_cases n
  · show Complex.I ^ 0 * Complex.I ^ 0 = 1
    simp
  · show Complex.I ^ 1 * Complex.I ^ 3 = 1
    rw [← pow_add]; exact Complex.I_pow_four
  · show Complex.I ^ 2 * Complex.I ^ 2 = 1
    rw [← pow_add]; exact Complex.I_pow_four
  · show Complex.I ^ 3 * Complex.I ^ 1 = 1
    rw [← pow_add]; exact Complex.I_pow_four

theorem zero_parts (s : Bool) : cpart s (⟨0, 0, 0, 0⟩ : Num4) = 0 := by
  cases s <;> apply Complex.ext <;> simp [cpart]

/-- Two ticks of the first way along one axis, through any links, from a joint where the first way is at p alone,
bring back to p its two parts turned by [[i, 1], [1, i]]: i times the part with the axis plus the part against, and
the part with plus i times the part against, for either side of the second way. -/
theorem two_ticks_back (k : Fin 3) (lnk : V3 → ZMod 4) (Φ : APFPaper6.TwoWaysGrid.JField) (p q : V3)
    (hΦ : ∀ q1 q2, q1 ≠ p → Φ q1 q2 = APFPaper6.TwoWaysGrid.zeroJ) :
    cpart true (APFSib.Links.tickFirstThrough k lnk (APFSib.Links.tickFirstThrough k lnk Φ) p q).1 =
      Complex.I * cpart true (Φ p q).1 + cpart true (Φ p q).2 ∧
    cpart false (APFSib.Links.tickFirstThrough k lnk (APFSib.Links.tickFirstThrough k lnk Φ) p q).1 =
      Complex.I * cpart false (Φ p q).1 + cpart false (Φ p q).2 ∧
    cpart true (APFSib.Links.tickFirstThrough k lnk (APFSib.Links.tickFirstThrough k lnk Φ) p q).2 =
      cpart true (Φ p q).1 + Complex.I * cpart true (Φ p q).2 ∧
    cpart false (APFSib.Links.tickFirstThrough k lnk (APFSib.Links.tickFirstThrough k lnk Φ) p q).2 =
      cpart false (Φ p q).1 + Complex.I * cpart false (Φ p q).2 := by
  have hbb : behind k (behind k p) ≠ p := by
    intro h
    fin_cases k
    · have := congrArg V3.x h; simp [behind] at this; omega
    · have := congrArg V3.y h; simp [behind] at this; omega
    · have := congrArg V3.z h; simp [behind] at this; omega
  have haa : ahead k (ahead k p) ≠ p := by
    intro h
    fin_cases k
    · have := congrArg V3.x h; simp [ahead] at this; omega
    · have := congrArg V3.y h; simp [ahead] at this; omega
    · have := congrArg V3.z h; simp [ahead] at this; omega
  have z1 := hΦ _ q hbb
  have z2 := hΦ _ q haa
  have hu := I_pow_neg (lnk (behind k p))
  have hv := I_pow_neg (lnk p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(first_with k lnk _ p q).1, (first_with k lnk Φ (behind k p) q).1, (first_against k lnk Φ (behind k p) q).1,
      ahead_behind_self, z1]
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    linear_combination (Complex.I * cpart true (Φ p q).1 - Complex.I * Complex.I * cpart true (Φ p q).2) * hu -
      cpart true (Φ p q).2 * Complex.I_mul_I
  · rw [(first_with k lnk _ p q).2, (first_with k lnk Φ (behind k p) q).2, (first_against k lnk Φ (behind k p) q).2,
      ahead_behind_self, z1]
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    linear_combination (Complex.I * cpart false (Φ p q).1 - Complex.I * Complex.I * cpart false (Φ p q).2) * hu -
      cpart false (Φ p q).2 * Complex.I_mul_I
  · rw [(first_against k lnk _ p q).1, (first_with k lnk Φ (ahead k p) q).1, (first_against k lnk Φ (ahead k p) q).1,
      NoCage.behind_ahead_self, z2]
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    linear_combination (cpart true (Φ p q).1 + Complex.I * cpart true (Φ p q).2) * (by rw [mul_comm]; exact hv :
      Complex.I ^ (-(lnk p)).val * Complex.I ^ (lnk p).val = 1)
  · rw [(first_against k lnk _ p q).2, (first_with k lnk Φ (ahead k p) q).2, (first_against k lnk Φ (ahead k p) q).2,
      NoCage.behind_ahead_self, z2]
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    linear_combination (cpart false (Φ p q).1 + Complex.I * cpart false (Φ p q).2) * (by rw [mul_comm]; exact hv :
      Complex.I ^ (-(lnk p)).val * Complex.I ^ (lnk p).val = 1)

theorem made_off (p : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    ∀ q1 q2, q1 ≠ p → APFPaper6.TwoWaysGrid.madePairF p u Ψ q1 q2 = APFPaper6.TwoWaysGrid.zeroJ := by
  intro q1 q2 h
  simp [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, h]

/-- The quarter turn about another axis, on success. The second way holds at p a number with parts A and B; the
pair's mark is made at p, on the same side or on opposite sides; the first way ticks twice along one axis and is
back at p; the second way ticks once along an axis and is found ahead on the side with it. The first way is left at p
with parts i(αA + βB) and αA - βB on the same side, βA - αB and i(αB + βA) on opposite sides, up to a turn by the
link: not a multiplication of the two parts, so a turn that moves the sphere's third axis when A and B have one
length. -/
theorem the_quarter_turn_about_another_axis (L : APFOne.Quarter.LinksQ) (k k' : Fin 3) (p : V3) (v : Num4)
    (φ : V3 → Num4) :
    (cpart true (APFSib.Links.tickSecondThrough k' (L k') (APFSib.Links.tickFirstThrough k (L k)
        (APFSib.Links.tickFirstThrough k (L k)
          (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)))) p (ahead k' p)).1 =
      Complex.I ^ (L k' p).val * (Complex.I * (cpart true v * cpart true (φ p) + cpart false v * cpart false (φ p))) ∧
     cpart true (APFSib.Links.tickSecondThrough k' (L k') (APFSib.Links.tickFirstThrough k (L k)
        (APFSib.Links.tickFirstThrough k (L k)
          (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)))) p (ahead k' p)).2 =
      Complex.I ^ (L k' p).val * (cpart true v * cpart true (φ p) - cpart false v * cpart false (φ p))) ∧
    (cpart true (APFSib.Links.tickSecondThrough k' (L k') (APFSib.Links.tickFirstThrough k (L k)
        (APFSib.Links.tickFirstThrough k (L k)
          (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)))) p (ahead k' p)).1 =
      Complex.I ^ (L k' p).val * (cpart false v * cpart true (φ p) - cpart true v * cpart false (φ p)) ∧
     cpart true (APFSib.Links.tickSecondThrough k' (L k') (APFSib.Links.tickFirstThrough k (L k)
        (APFSib.Links.tickFirstThrough k (L k)
          (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ)))) p (ahead k' p)).2 =
      Complex.I ^ (L k' p).val * (Complex.I * (cpart true v * cpart false (φ p) + cpart false v * cpart true (φ p)))) := by
  obtain ⟨s1, s2, s3, s4⟩ := same_parts (APFPaper6.TwoWays.pairOf v (φ p))
  obtain ⟨o1, o2, o3, o4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v (φ p))
  obtain ⟨b1, b2, b3, b4⟩ := two_ticks_back k (L k) _ p p (made_off p true _)
  obtain ⟨c1, c2, c3, c4⟩ := two_ticks_back k (L k) _ p p (made_off p false _)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [(second_ahead k' (L k') _ p p).1, b1, b2, made_at]
    simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
    rw [s1, s2, s3, s4, pair_tt, pair_ff]; ring
  · rw [(second_ahead k' (L k') _ p p).2, b3, b4, made_at]
    simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
    rw [s1, s2, s3, s4, pair_tt, pair_ff]
    linear_combination (Complex.I ^ (L k' p).val * (cpart false v * cpart false (φ p))) * Complex.I_mul_I
  · rw [(second_ahead k' (L k') _ p p).1, c1, c2, made_at]
    simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
    rw [o1, o2, o3, o4, pair_tf, pair_ft]
    linear_combination (Complex.I ^ (L k' p).val * (cpart true v * cpart false (φ p))) * Complex.I_mul_I
  · rw [(second_ahead k' (L k') _ p p).2, c3, c4, made_at]
    simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
    rw [o1, o2, o3, o4, pair_tf, pair_ft]; ring

/-- On failure, found two places ahead on the side with the axis, the first way leaves the second way at p holding the
first way's parts multiplied by A and by i B (same side), or by i A and by B (opposite sides), up to a turn by the
links: the number is not lost. -/
theorem on_failure_the_number_is_on_the_second_way (L : APFOne.Quarter.LinksQ) (k : Fin 3) (p : V3) (v : Num4)
    (φ : V3 → Num4) :
    (cpart true (APFSib.Links.tickFirstThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ))) (ahead k (ahead k p)) p).1 =
      Complex.I ^ (L k (ahead k p)).val * (Complex.I ^ (L k p).val * (cpart true v * cpart true (φ p))) ∧
     cpart false (APFSib.Links.tickFirstThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ))) (ahead k (ahead k p)) p).1 =
      Complex.I ^ (L k (ahead k p)).val * (Complex.I ^ (L k p).val *
        (Complex.I * (cpart false v * cpart false (φ p))))) ∧
    (cpart true (APFSib.Links.tickFirstThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ))) (ahead k (ahead k p)) p).1 =
      Complex.I ^ (L k (ahead k p)).val * (Complex.I ^ (L k p).val * (Complex.I * (cpart false v * cpart true (φ p)))) ∧
     cpart false (APFSib.Links.tickFirstThrough k (L k) (APFSib.Links.tickFirstThrough k (L k)
        (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ))) (ahead k (ahead k p)) p).1 =
      Complex.I ^ (L k (ahead k p)).val * (Complex.I ^ (L k p).val * (cpart true v * cpart false (φ p)))) := by
  have haa : ahead k (ahead k p) ≠ p := by
    intro h
    fin_cases k
    · have := congrArg V3.x h; simp [ahead] at this; omega
    · have := congrArg V3.y h; simp [ahead] at this; omega
    · have := congrArg V3.z h; simp [ahead] at this; omega
  obtain ⟨s1, s2, s3, s4⟩ := same_parts (APFPaper6.TwoWays.pairOf v (φ p))
  obtain ⟨o1, o2, o3, o4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v (φ p))
  have zt := made_off p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ) _ p haa
  have zf := made_off p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) φ) _ p haa
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals first
    | rw [(first_with k (L k) _ (ahead k (ahead k p)) p).1, NoCage.behind_ahead_self,
        (first_with k (L k) _ (ahead k p) p).1, (first_against k (L k) _ (ahead k p) p).1, NoCage.behind_ahead_self]
    | rw [(first_with k (L k) _ (ahead k (ahead k p)) p).2, NoCage.behind_ahead_self,
        (first_with k (L k) _ (ahead k p) p).2, (first_against k (L k) _ (ahead k p) p).2, NoCage.behind_ahead_self]
  all_goals first | rw [zt] | rw [zf]
  all_goals simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
  all_goals rw [made_at]; simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  · rw [s1, s3, pair_tt]; ring
  · rw [s2, s4, pair_ff]; ring
  · rw [o1, o3, pair_ft]; ring
  · rw [o2, o4, pair_tf]; ring

/-- The world's own making of the pair's mark (the tied grid's fragment `mkPair`, kept in the quarter-turn one world)
leaves on the joint exactly `madePairF`: the making used above is the world's. -/
theorem the_worlds_making_of_the_pairs_mark_acts_by_madePairF (c : APFPaper6.TiedGrid.Ctx) (p : V3) (u : Bool)
    (x : APFPaper6.TiedGrid.St) :
    (APFPaper6.TiedGrid.madePair c p u x).2 = APFPaper6.TwoWaysGrid.madePairF p u x.2 := rfl

/-- The unit number with the axis is its own mirror. -/
theorem e1_mirror : APFOne.Mirror.mirrorNum e1 = iPow 0 e1 := by decide

/-- The unit number against the axis is its mirror turned a half turn. -/
theorem e2_mirror : APFOne.Mirror.mirrorNum e2 = iPow 2 e2 := by decide

end APFSib.WorldsWords

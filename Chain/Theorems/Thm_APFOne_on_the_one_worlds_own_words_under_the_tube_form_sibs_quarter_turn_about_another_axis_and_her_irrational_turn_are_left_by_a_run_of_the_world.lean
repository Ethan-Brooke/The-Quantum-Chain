/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 290, 2026-11-29; not gated, not reviewed)
name: APFOne_on_the_one_worlds_own_words_under_the_tube_form_sibs_quarter_turn_about_another_axis_and_her_irrational_turn_are_left_by_a_run_of_the_world
title: On the one world's own words, under the tube form: every run of the one world's word of the pair's making, four ticks of the first way and one of the second leaves Sib's quarter turn about another axis; and every run of its word of thirteen ticks of the second way, the pair's making and one more tick leaves Sib's irrational turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 07:40 Pacific: "can you make the small proof you mentioned?".
 This seat's pass 290 file on a way's ticks as the one world's words (the_one_worlds_quarter_turn_word,
 the_one_worlds_irrational_turn_word, four_axes, thirteen_axes); Sib's file of 2026-11-28 23:25
 (APFSib.OneWorldWords: the_one_worlds_quarter_turn_about_another_axis, the_one_worlds_irrational_turn), carried byte
 for byte.
status: Theorems about the quarter-turn one world as filed, under the tube form where named. Nothing is derived from
 the inputs.
statement: in words.
 1. (the_one_worlds_own_word_leaves_the_quarter_turn) In the quarter-turn one world, from grid context (0, c2), from
    any state whose first way's links are the tube form's and whose joint is the first way at the origin with the
    number v and the second way with the field φ: every run of the one world's word of the pair's making at the
    origin on the side with the axis, four ticks of the first way and one tick of the second leaves the first way, at
    (1,0,1) with the second way found ahead along the second way's next axis, with the parts i(αA + βB) and
    i(βB - αA), up to a turn by the second way's link there; α and β are v's parts and A and B are φ's at the origin.
 2. (the_one_worlds_own_word_leaves_the_irrational_turn) From grid context (c1, 1), from any state whose second way's
    links are the tube form's and whose joint is the first way at the origin with v and the second way's unit number
    at (0,0,1) on the side with the axis: every run of the one world's word of thirteen ticks of the second way, the
    pair's making at the origin on that side and one more tick of the second way leaves the first way at the origin,
    with the second way found ahead, with its parts times 8 + 12i and times i(-8 + 12i), up to a turn by the link.
note: With these, Sib's two turns are read on runs of the one world's own words, not on lists of ticks: point (b) of
 this seat's matched reading of 07:24 is closed for her items 4 and 6. The runs need the pair's mark open where it is
 made; the theorems are said of every run there is. Not typed here: the fragment with items (i) to (iv), the limit, a
 miss of the four ticks, or a fresh second way. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_word_of_n_ticks_of_one_way_runs_its_number_along_its_axes_in_turn_through_its_own_links_and_the_turn_words_are_the_worlds_words
import Theorems.Thm_APFSib_in_the_one_world_the_pairs_making_and_each_ways_ticks_along_its_next_axis_read_x_exactly_turn_by_an_angle_that_never_comes_back_and_by_a_quarter_turn_about_another_axis

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.TicksAsWords
open APFPaper1.Continuation APFBridge

/-- Every run of the one world's word of the quarter turn, under the tube form, leaves Sib's quarter turn about
another axis. -/
theorem the_one_worlds_own_word_leaves_the_quarter_turn (b : APFOne.MCtx) (c2 : Fin 3) (v : Num4) (φ : V3 → Num4)
    (x : APFOne.Quarter.StQ (((0 : Fin 3), c2), b)) (hL : x.1.2.1 = APFOne.TubeForm.tubeFormLinks)
    (hx : x.1.1.2 = APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ)
    (z : APFOne.Quarter.StQ (((endFirst ((0 : Fin 3), c2) 4).1, (endFirst ((0 : Fin 3), c2) 4).2 + 1), b))
    (h : Executes APFOne.Quarter.stepQO
      (Word.cons (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.mkPair ((0 : Fin 3), c2) ⟨0, 0, 0⟩ true))
        ((ticksFirst b ((0 : Fin 3), c2) 4).append
          (Word.single (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 (endFirst ((0 : Fin 3), c2) 4)))))) x z) :
    cpart true (z.1.1.2 ⟨1, 0, 1⟩ (ahead (c2 + 1) ⟨0, 0, 0⟩)).1 =
      Complex.I ^ (x.1.2.2 (c2 + 1) ⟨0, 0, 0⟩).val * (Complex.I * (cpart true v * cpart true (φ ⟨0, 0, 0⟩) +
        cpart false v * cpart false (φ ⟨0, 0, 0⟩))) ∧
    cpart true (z.1.1.2 ⟨1, 0, 1⟩ (ahead (c2 + 1) ⟨0, 0, 0⟩)).2 =
      Complex.I ^ (x.1.2.2 (c2 + 1) ⟨0, 0, 0⟩).val * (Complex.I * (cpart false v * cpart false (φ ⟨0, 0, 0⟩) -
        cpart true v * cpart true (φ ⟨0, 0, 0⟩))) := by
  obtain ⟨-, hz⟩ := (the_one_worlds_quarter_turn_word b ((0 : Fin 3), c2) ⟨0, 0, 0⟩ true x z).mp h
  rw [hz]
  simp only
  rw [hL, hx, four_axes]
  exact APFSib.OneWorldWords.the_one_worlds_quarter_turn_about_another_axis (c2 + 1) (x.1.2.2 (c2 + 1)) v φ

/-- Every run of the one world's word of the irrational turn, under the tube form, leaves Sib's irrational turn. -/
theorem the_one_worlds_own_word_leaves_the_irrational_turn (b : APFOne.MCtx) (c1 : Fin 3) (v : Num4)
    (x : APFOne.Quarter.StQ ((c1, (1 : Fin 3)), b)) (hL : x.1.2.2 = APFOne.TubeForm.tubeFormLinks)
    (hx : x.1.1.2 = APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) (onlyAt ⟨0, 0, 1⟩ e1))
    (z : APFOne.Quarter.StQ (((endSecond (c1, (1 : Fin 3)) 13).1, (endSecond (c1, (1 : Fin 3)) 13).2 + 1), b))
    (h : Executes APFOne.Quarter.stepQO
      ((ticksSecond b (c1, (1 : Fin 3)) 13).append
        (Word.cons (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.mkPair (endSecond (c1, (1 : Fin 3)) 13) ⟨0, 0, 0⟩ true))
          (Word.single (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 (endSecond (c1, (1 : Fin 3)) 13)))))) x z) :
    cpart true (z.1.1.2 ⟨0, 0, 0⟩ (ahead ((endSecond (c1, (1 : Fin 3)) 13).2 + 1) ⟨0, 0, 0⟩)).1 =
      Complex.I ^ (x.1.2.2 ((endSecond (c1, (1 : Fin 3)) 13).2 + 1) ⟨0, 0, 0⟩).val *
        (cpart true v * (8 + 12 * Complex.I)) ∧
    cpart true (z.1.1.2 ⟨0, 0, 0⟩ (ahead ((endSecond (c1, (1 : Fin 3)) 13).2 + 1) ⟨0, 0, 0⟩)).2 =
      Complex.I ^ (x.1.2.2 ((endSecond (c1, (1 : Fin 3)) 13).2 + 1) ⟨0, 0, 0⟩).val *
        (Complex.I * (cpart false v * (-8 + 12 * Complex.I))) := by
  obtain ⟨-, hz⟩ := (the_one_worlds_irrational_turn_word b (c1, (1 : Fin 3)) ⟨0, 0, 0⟩ true x z).mp h
  rw [hz]
  simp only
  have e := APFSib.OneWorldWords.the_one_worlds_irrational_turn ((endSecond (c1, (1 : Fin 3)) 13).2 + 1)
    (x.1.2.2 ((endSecond (c1, (1 : Fin 3)) 13).2 + 1)) v
  rw [← hx, ← hL, ← thirteen_axes] at e
  exact e

end APFOne.TicksAsWords

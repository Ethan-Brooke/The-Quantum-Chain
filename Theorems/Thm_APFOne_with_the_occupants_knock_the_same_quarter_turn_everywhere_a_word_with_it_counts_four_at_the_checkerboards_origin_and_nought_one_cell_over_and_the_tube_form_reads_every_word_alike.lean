/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOne_with_the_occupants_knock_the_same_quarter_turn_everywhere_a_word_with_it_counts_four_at_the_checkerboards_origin_and_nought_one_cell_over_and_the_tube_form_reads_every_word_alike
title: With the occupant's knock the same quarter turn at every place, a word of four ticks and one knock counts four at the checkerboard's origin and nought one cell over. Under the tube form every word, moved one cell, reads one cell over what it reads here. So the checkerboard hands do not have every count alike one cell over, and the tube form does
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 06:08 Pacific, "A" (record 180): ruling A includes
 the order of the ring's reading, so the occupant's knock is the same quarter turn at every place. NOTE pass 599,
 section 2: the knock-against-loop word under both link patterns, to be typed. Row 492 (the world's own steps and
 their run). Row 497 (a place moved, the links read from moved places, the checkerboard hands and the tube form one
 cell over, the row a place reads through links turned over). Row 503 (the occupant's knock as a quarter turn at
 its place, and its five-step words).
status: PROVED as stated, about the SUPPLIED world's own run of row 492 through the links named. Nothing is derived
 from the inputs.
statement: in words.
 1. Through any links, a word moved by a, run on a field read from places moved by a, reads at a place moved by a
    what the word reads through the links read from moved places. This holds for every word: ticks, makings, the
    common knock and the occupant's knock. So the row a place moved by a reads, from a place moved by a, of the
    word moved by a, is the row through the links read from moved places.
 2. Under the tube form, every word moved one cell along the second axis, from every start one cell over, reads one
    cell over what it reads here. So every count of every word is alike one cell over.
 3. Under the checkerboard hands, every word of ticks and common knocks reads one cell over, from each unit start,
    the count it reads here.
 4. The word is: a tick along the first axis, the occupant's knock one step ahead along it, then ticks along the
    second, first and second axes. Start from the part with the axis held at the origin alone, and read the side
    against the axis at the origin.
    - Under the checkerboard hands it reads 2i, count four. Moved one cell along the second axis, it reads nought,
      count nought.
    - Under the tube form it reads 2i, count four, here and one cell over.
    - At nought links it reads 1 + i, count two.
 5. Under the checkerboard hands, one cell over:
    - with the knock taken three times, its reverse, the count is four, as here;
    - the word mirrored (the first two axes exchanged, the knock at the mirrored place) also counts four, as here,
      with the knock unchanged.
    The occupant's knock three times is the knock reversed: it turns each side by minus i.
 6. So the checkerboard hands do not have every count alike one cell over, and the tube form does. No links with
    every count alike one cell over are the checkerboard hands.
note: What it shows. With the occupant's knock the same quarter turn at every place (record 180), one count of one
 five-step word tells the checkerboard's origin from the place one cell over: four against nought. Words of ticks
 and common knocks alone cannot do this (statement 3). Under the tube form nothing read at a place differs one cell
 over. By script (planar words of up to five steps, the knock among the nine places nearest the origin, every
 reading place among them), two maps carry every count at the checkerboard's origin to the place one cell over:
 the move one cell with the knock reversed, as in the first item of statement 5; and the move with the mirror that
 exchanges the first two axes, which keeps the knock, as in the second item. The first is out by record 180. The
 second is a mirror flip in the plane. What this is not. It is not a reading of H (record 135 (b)): H as ruled is
 a symmetry of the grid that keeps the loop counts, with no mirror flip, and the proper map (x, y, z) to
 (y, x + 2, -z) keeps the checkerboard's loop counts and takes the origin one cell over; on words in the plane its
 action is that of the mirror. It does not state that the checkerboard is ruled out, and it does not state K4's
 clause 27 at any two places. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AStepAndAWordMovedAlongTheGridAndEveryCountOfEveryWordAlikeOneCellOver
import Theorems.Thm_APFOne_through_the_links_turned_over_every_hand_of_three_tables_is_reversed_so_under_the_checkerboard_hands_it_turns_over_one_cell_over_and_under_the_tube_form_it_does_not
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.TheHandOfAPlace
  APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheKnockTellsTheCell

/-! ### 1. A moved word -/

theorem knockAt_shift (q a : V3) (ψ : V3 → Num4) (x : V3) :
    knockAtW (shiftV q a) ψ (shiftV x a) = knockAtW q (fun y => ψ (shiftV y a)) x := by
  simp only [knockAtW, shiftV, add_left_inj]

theorem make_shift (q a : V3) (s : Bool) (ψ : V3 → Num4) :
    (fun x => makeW (shiftV q a) s ψ (shiftV x a)) = makeW q s (fun y => ψ (shiftV y a)) := by
  simp only [makeW]
  exact onlyAt_shift q a _

theorem a_moved_word_run_on_a_moved_field_reads_at_a_moved_place_what_it_reads_through_the_links_read_from_moved_places
    (L : Fin 3 → V3 → ZMod 4) (a : V3) (l : List WorldStep) :
    ∀ ψ : V3 → Num4, (fun x => runW L (moveWord a l) ψ (shiftV x a)) =
      runW (pullL a L) l (fun x => ψ (shiftV x a)) := by
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    cases st with
    | tick k =>
      show (fun x => runW L (.tick k :: moveWord a l) ψ (shiftV x a)) = _
      simp only [runW]
      rw [ih]
      congr 1
      funext x
      exact tick_shift k L a ψ x
    | make q s =>
      show (fun x => runW L (.make (shiftV q a) s :: moveWord a l) ψ (shiftV x a)) = _
      simp only [runW]
      rw [ih, make_shift]
    | knock =>
      show (fun x => runW L (.knock :: moveWord a l) ψ (shiftV x a)) = _
      simp only [runW]
      rw [ih]
    | knockAt q =>
      show (fun x => runW L (.knockAt (shiftV q a) :: moveWord a l) ψ (shiftV x a)) = _
      simp only [runW]
      rw [ih]
      congr 1
      funext x
      exact knockAt_shift q a ψ x

theorem a_moved_word_from_a_moved_place_reads_at_a_moved_place_what_it_reads_through_the_links_read_from_moved_places
    (L : Fin 3 → V3 → ZMod 4) (a : V3) (l : List WorldStep) (p q : V3) (v : Num4) :
    runW L (moveWord a l) (onlyAt (shiftV p a) v) (shiftV q a) = runW (pullL a L) l (onlyAt p v) q := by
  have h : runW L (moveWord a l) (onlyAt (shiftV p a) v) (shiftV q a) =
      runW (pullL a L) l (fun x => onlyAt (shiftV p a) v (shiftV x a)) q :=
    congrFun (a_moved_word_run_on_a_moved_field_reads_at_a_moved_place_what_it_reads_through_the_links_read_from_moved_places
      L a l (onlyAt (shiftV p a) v)) q
  rw [h, onlyAt_shift]

theorem the_row_of_a_moved_word_at_moved_places_is_the_row_through_the_links_read_from_moved_places
    (L : Fin 3 → V3 → ZMod 4) (a : V3) (l : List WorldStep) (p q : V3) (s : Bool) :
    readRow L (moveWord a l) (shiftV p a) (shiftV q a) s = readRow (pullL a L) l p q s := by
  simp only [readRow,
    a_moved_word_from_a_moved_place_reads_at_a_moved_place_what_it_reads_through_the_links_read_from_moved_places]

/-! ### 2. The tube form, one cell over -/

theorem under_the_tube_form_every_word_moved_one_cell_reads_one_cell_over_what_it_reads_here
    (l : List WorldStep) (p q : V3) (v : Num4) :
    runW tubeLinks (moveWord cellY l) (onlyAt (shiftV p cellY) v) (shiftV q cellY) =
      runW tubeLinks l (onlyAt p v) q := by
  rw [a_moved_word_from_a_moved_place_reads_at_a_moved_place_what_it_reads_through_the_links_read_from_moved_places,
    the_tube_form_read_one_cell_over_is_the_tube_form]

theorem under_the_tube_form_every_count_of_every_word_is_alike_one_cell_over : CountsAlikeOneCellOver tubeLinks := by
  intro l p q s j
  rw [the_row_of_a_moved_word_at_moved_places_is_the_row_through_the_links_read_from_moved_places,
    the_tube_form_read_one_cell_over_is_the_tube_form]

/-! ### 3. The checkerboard hands: words of ticks and common knocks -/

theorem sg_normSq (j : Fin 2) : Complex.normSq (sg j) = 1 := by
  fin_cases j <;> simp [sg]

theorem normSq_of_a_unit (ε : ℂ) (h : star ε * ε = 1) : Complex.normSq ε = 1 := by
  have h2 : ((Complex.normSq ε : ℝ) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]
    exact h
  exact_mod_cast h2

theorem under_the_checkerboard_hands_every_count_of_a_word_of_ticks_and_common_knocks_is_alike_one_cell_over
    (l : List WorldStep) (hl : Moveless l) (p q : V3) (s : Bool) (j : Fin 2) :
    Complex.normSq (readRow cbLinks (moveWord cellY l) (shiftV p cellY) (shiftV q cellY) s j) =
      Complex.normSq (readRow cbLinks l p q s j) := by
  rw [the_row_of_a_moved_word_at_moved_places_is_the_row_through_the_links_read_from_moved_places,
    the_checkerboard_hands_read_one_cell_over_are_the_checkerboard_hands_turned_over]
  obtain ⟨ε, hε, hrow⟩ := readRow_negL (negL cbLinks) l hl p q s
  rw [negL_negL] at hrow
  rw [hrow j, Complex.normSq_mul, Complex.normSq_mul, normSq_of_a_unit ε hε, sg_normSq]
  have hs : Complex.normSq (star (readRow cbLinks l p q s j)) = Complex.normSq (readRow cbLinks l p q s j) :=
    Complex.normSq_conj _
  rw [hs]
  ring

/-! ### 4. The word with the occupant's knock -/

theorem the_count_against_the_axis (a b c d : ℤ) :
    Complex.normSq (partC false ⟨a, b, c, d⟩) = (c : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
  simp [partC, toC, Complex.normSq_apply]
  ring

theorem the_occupants_knock_three_times_is_the_knock_reversed (s : Bool) (v : Num4) :
    partC s (iTurn (iTurn (iTurn v))) = -Complex.I * partC s v := by
  rw [partC_iTurn, partC_iTurn, partC_iTurn]
  linear_combination (Complex.I * partC s v) * Complex.I_sq

theorem under_the_checkerboard_hands_the_word_with_the_knock_reads_two_i_at_the_origin :
    runW cbLinks [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)
      ⟨0, 0, 0⟩ = ⟨1, 1, 0, 2⟩ := by
  decide

theorem under_the_checkerboard_hands_the_word_moved_one_cell_reads_nought_against_the_axis_one_cell_over :
    runW cbLinks (moveWord cellY [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1])
      (onlyAt (shiftV ⟨0, 0, 0⟩ cellY) ⟨1, 0, 0, 0⟩) (shiftV ⟨0, 0, 0⟩ cellY) = ⟨1, 1, 0, 0⟩ := by
  decide

theorem under_the_checkerboard_hands_one_cell_over_with_the_knock_reversed_the_word_reads_two_i :
    runW cbLinks [.tick 0, .knockAt ⟨1, 2, 0⟩, .knockAt ⟨1, 2, 0⟩, .knockAt ⟨1, 2, 0⟩, .tick 1, .tick 0, .tick 1]
      (onlyAt ⟨0, 2, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 2, 0⟩ = ⟨1, -1, 0, 2⟩ := by
  decide

theorem under_the_checkerboard_hands_one_cell_over_the_mirrored_word_reads_two_i :
    runW cbLinks [.tick 1, .knockAt ⟨0, 3, 0⟩, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 2, 0⟩ ⟨1, 0, 0, 0⟩)
      ⟨0, 2, 0⟩ = ⟨1, 1, 0, 2⟩ := by
  decide

theorem under_the_tube_form_the_word_with_the_knock_reads_two_i_at_the_origin :
    runW tubeLinks [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)
      ⟨0, 0, 0⟩ = ⟨1, 1, 0, 2⟩ := by
  decide

theorem at_nought_links_the_word_with_the_knock_reads_one_plus_i_at_the_origin :
    runW (fun _ _ => 0) [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)
      ⟨0, 0, 0⟩ = ⟨1, 1, 1, 1⟩ := by
  decide

theorem under_the_checkerboard_hands_the_word_with_the_knock_counts_four_at_the_origin_and_nought_one_cell_over :
    Complex.normSq (readRow cbLinks [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1]
      ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0) = 4 ∧
    Complex.normSq (readRow cbLinks (moveWord cellY [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1])
      (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) false 0) = 0 := by
  constructor
  · simp only [readRow, Matrix.cons_val_zero]
    rw [under_the_checkerboard_hands_the_word_with_the_knock_reads_two_i_at_the_origin, the_count_against_the_axis]
    norm_num
  · simp only [readRow, Matrix.cons_val_zero]
    rw [under_the_checkerboard_hands_the_word_moved_one_cell_reads_nought_against_the_axis_one_cell_over,
      the_count_against_the_axis]
    norm_num

theorem under_the_checkerboard_hands_one_cell_over_the_knock_reversed_and_the_mirrored_word_each_count_four :
    Complex.normSq (readRow cbLinks
      [.tick 0, .knockAt ⟨1, 2, 0⟩, .knockAt ⟨1, 2, 0⟩, .knockAt ⟨1, 2, 0⟩, .tick 1, .tick 0, .tick 1]
      ⟨0, 2, 0⟩ ⟨0, 2, 0⟩ false 0) = 4 ∧
    Complex.normSq (readRow cbLinks [.tick 1, .knockAt ⟨0, 3, 0⟩, .tick 0, .tick 1, .tick 0]
      ⟨0, 2, 0⟩ ⟨0, 2, 0⟩ false 0) = 4 := by
  constructor
  · simp only [readRow, Matrix.cons_val_zero]
    rw [under_the_checkerboard_hands_one_cell_over_with_the_knock_reversed_the_word_reads_two_i,
      the_count_against_the_axis]
    norm_num
  · simp only [readRow, Matrix.cons_val_zero]
    rw [under_the_checkerboard_hands_one_cell_over_the_mirrored_word_reads_two_i, the_count_against_the_axis]
    norm_num

theorem under_the_tube_form_the_word_with_the_knock_counts_four_here_and_one_cell_over :
    Complex.normSq (readRow tubeLinks [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1]
      ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0) = 4 ∧
    Complex.normSq (readRow tubeLinks (moveWord cellY [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1])
      (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) false 0) = 4 := by
  have h0 : Complex.normSq (readRow tubeLinks [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1]
      ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0) = 4 := by
    simp only [readRow, Matrix.cons_val_zero]
    rw [under_the_tube_form_the_word_with_the_knock_reads_two_i_at_the_origin, the_count_against_the_axis]
    norm_num
  refine ⟨h0, ?_⟩
  rw [under_the_tube_form_every_count_of_every_word_is_alike_one_cell_over]
  exact h0

theorem at_nought_links_the_word_with_the_knock_counts_two_at_the_origin :
    Complex.normSq (readRow (fun _ _ => 0) [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1]
      ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0) = 2 := by
  simp only [readRow, Matrix.cons_val_zero]
  rw [at_nought_links_the_word_with_the_knock_reads_one_plus_i_at_the_origin, the_count_against_the_axis]
  norm_num

/-! ### 5. The checkerboard hands and the tube form -/

theorem the_checkerboard_hands_do_not_have_every_count_alike_one_cell_over : ¬ CountsAlikeOneCellOver cbLinks := by
  intro h
  have e := h [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0
  obtain ⟨h4, h0⟩ :=
    under_the_checkerboard_hands_the_word_with_the_knock_counts_four_at_the_origin_and_nought_one_cell_over
  rw [h4, h0] at e
  norm_num at e

theorem links_with_every_count_alike_one_cell_over_are_not_the_checkerboard_hands (L : Fin 3 → V3 → ZMod 4)
    (h : CountsAlikeOneCellOver L) : L ≠ cbLinks := by
  rintro rfl
  exact the_checkerboard_hands_do_not_have_every_count_alike_one_cell_over h

theorem with_the_occupants_knock_the_checkerboards_cell_is_told_apart_and_the_tube_forms_is_not :
    CountsAlikeOneCellOver tubeLinks ∧ ¬ CountsAlikeOneCellOver cbLinks ∧
      (∀ (l : List WorldStep), Moveless l → ∀ (p q : V3) (s : Bool) (j : Fin 2),
        Complex.normSq (readRow cbLinks (moveWord cellY l) (shiftV p cellY) (shiftV q cellY) s j) =
          Complex.normSq (readRow cbLinks l p q s j)) :=
  ⟨under_the_tube_form_every_count_of_every_word_is_alike_one_cell_over,
    the_checkerboard_hands_do_not_have_every_count_alike_one_cell_over,
    fun l hl p q s j =>
      under_the_checkerboard_hands_every_count_of_a_word_of_ticks_and_common_knocks_is_alike_one_cell_over l hl p q s j⟩

end APFOne.TheKnockTellsTheCell

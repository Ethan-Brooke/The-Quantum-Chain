/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_the_worlds_knock_on_each_part_is_the_twist_with_the_first_output_crossed_a_link_is_it_done_n_times_the_tube_forms_turned_squares_take_it_once_the_checkerboards_half_reversed
title: The world's knock, on each part of a way's number, is the twist with the first output crossed, and a link
 of n quarter turns on a step is that twist done n times. Read as one Gaussian number a link of n is i to the n.
 Round every turned square of the tube form, read in the order of the first two axes, the links take the twist
 once. In the checkerboard, the square at a cell's corner takes it once and the square two along takes the
 reverse twist
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 07:40 Pacific: "yes - this is exciting - its the
 occupant." That answered this seat's question: should it start testing whether a loop of the grid is a circuit
 of the raw form's strip, with the twist's sense the knock's. Also drawn on: pass 602's definitions (twistL,
 twistR, toG, iU), Sib's tick through links (iTurn, iPow), and the hand file's two patterns (tubeLinks,
 cbLinks).
status: PROVED as stated. Arithmetic of whole numbers and Gaussian integers, and the tree's definitions as they
 stand. Nothing is derived from the inputs.
statement: in words.
 1. The world's knock (iTurn), on the part with the axis and on the part against it, read as pairs of whole
    numbers, is twistL: the exchange with the first output crossed.
 2. A link of n quarter turns (iPow n) is, on each part, twistL done n times. Read as one Gaussian number it is
    i to the n.
 3. A link of one is the knock. A link of three, which is minus one, is twistR on each part: the reverse twist.
    The two are not the same.
 4. The tube form. Round the square whose lower corner is at even places in the first two axes, read in their
    order, the links add to one. Round every other square they add to nought.
 5. The checkerboard. Round the square whose lower corner is at multiples of four the links add to one. Round
    the square two along either axis they add to minus one. Round the square two along both they add to one.
 6. So, carried round a turned square, the tube form's links are the knock once, and the checkerboard's are the
    knock on half the turned squares and the reverse twist on the other half.
note: The reading. Pass 602 typed that the twist is the exchange of a place's two outputs with one crossed, and
 that the knock is the twist. Statements 1 to 3 show that the tree already uses this one operation on every step
 of the grid: a link is the occupant's knock, taken as a way crosses the step. The run's check, by script in
 NOTE pass 603, is that a way carried once round a square, compared with the same circuit at nought links, turns
 by the links' sum there, in both patterns and from every corner. The tick's own crossing (the relay's i) gives
 no sense: from the corners where both ways round end in the same part they meet the same crossings, and the
 mirror that swaps two axes is a symmetry of the run at nought links (pass 601). So the turn of a loop is the
 knock carried on its steps, and nothing else in the run gives one. Which sense each turned square takes is set
 in the links, square by square. That every turned square takes the knock, and not its reverse, is not shown
 here. It is the call at issue (record 138's clause 27 on the world).
 What this is not.
 - It does not show that a circuit of the raw form's strip is a loop of the grid. It shows that the loop's turn
   is the same operation as the strip's twist.
 - It does not exclude the checkerboard from the world. The run is mirror-symmetric at nought links, and the
   links are supplied.
 - It does not fix the orientation of the plane. Turned over, the tube form takes the reverse twist on every
   turned square.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_ThePlacesTwoOutputsAsSignsAndAsOneGaussianNumberThePlainExchangeTheSignedExchangeAndTheTwoTwists
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false

namespace APFOccupant.StripCircuit.Grid

open APFOccupant.StripCircuit APFSib.Links APFOne.TheHandOfAPlace
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

/-! ### 1. The world's knock on each part -/

theorem the_worlds_knock_in_parts (q : Num4) : iTurn q = ⟨-q.x, q.r, -q.z, q.y⟩ := by
  unfold iTurn turnInPlace qmul
  ext <;> simp

theorem the_worlds_knock_on_the_part_with_the_axis_is_the_twist (q : Num4) :
    ((iTurn q).r, (iTurn q).x) = twistL (q.r, q.x) := by
  rw [the_worlds_knock_in_parts]; rfl

theorem the_worlds_knock_on_the_part_against_the_axis_is_the_twist (q : Num4) :
    ((iTurn q).y, (iTurn q).z) = twistL (q.y, q.z) := by
  rw [the_worlds_knock_in_parts]; rfl

/-! ### 2. A link is the twist done n times -/

theorem the_knock_done_m_times_is_the_twist_done_m_times (m : ℕ) (q : Num4) :
    ((iTurn^[m] q).r, (iTurn^[m] q).x) = twistL^[m] (q.r, q.x) ∧
    ((iTurn^[m] q).y, (iTurn^[m] q).z) = twistL^[m] (q.y, q.z) := by
  induction m generalizing q with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← the_worlds_knock_on_the_part_with_the_axis_is_the_twist,
      ← the_worlds_knock_on_the_part_against_the_axis_is_the_twist]
    exact ih (iTurn q)

theorem a_link_of_n_is_the_twist_done_n_times_on_each_part (n : ZMod 4) (q : Num4) :
    ((iPow n q).r, (iPow n q).x) = twistL^[n.val] (q.r, q.x) ∧
    ((iPow n q).y, (iPow n q).z) = twistL^[n.val] (q.y, q.z) :=
  the_knock_done_m_times_is_the_twist_done_m_times n.val q

theorem the_twist_read_as_one_gaussian_number (x : ℤ × ℤ) : toG (twistL x) = iU * toG x := by
  ext <;> simp [toG, twistL, iU, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem the_twist_done_m_times_read_as_one_gaussian_number (m : ℕ) (x : ℤ × ℤ) :
    toG (twistL^[m] x) = iU ^ m * toG x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, the_twist_read_as_one_gaussian_number, pow_succ, mul_assoc]

theorem a_link_of_n_read_as_one_gaussian_number_is_i_to_the_n (n : ZMod 4) (q : Num4) :
    toG ((iPow n q).r, (iPow n q).x) = iU ^ n.val * toG (q.r, q.x) ∧
    toG ((iPow n q).y, (iPow n q).z) = iU ^ n.val * toG (q.y, q.z) := by
  obtain ⟨h1, h2⟩ := a_link_of_n_is_the_twist_done_n_times_on_each_part n q
  exact ⟨by rw [h1, the_twist_done_m_times_read_as_one_gaussian_number],
    by rw [h2, the_twist_done_m_times_read_as_one_gaussian_number]⟩

/-! ### 3. A link of one is the knock; a link of three is the reverse twist -/

theorem a_link_of_one_is_the_knock (q : Num4) : iPow 1 q = iTurn q := rfl

theorem the_twist_done_three_times_is_the_reverse_twist (x : ℤ × ℤ) : twistL^[3] x = twistR x := by
  show twistL (twistL (twistL x)) = twistR x
  simp [twistL, twistR]

theorem a_link_of_three_is_the_reverse_twist_on_each_part (q : Num4) :
    ((iPow 3 q).r, (iPow 3 q).x) = twistR (q.r, q.x) ∧
    ((iPow 3 q).y, (iPow 3 q).z) = twistR (q.y, q.z) := by
  obtain ⟨h1, h2⟩ := a_link_of_n_is_the_twist_done_n_times_on_each_part 3 q
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rw [h3, the_twist_done_three_times_is_the_reverse_twist] at h1 h2
  exact ⟨h1, h2⟩

theorem a_link_of_minus_one_is_a_link_of_three : (-1 : ZMod 4) = 3 := by decide

theorem the_reverse_twist_is_not_the_knock : iPow 3 ⟨1, 0, 0, 0⟩ ≠ iTurn ⟨1, 0, 0, 0⟩ := by
  intro h
  have h1 := (a_link_of_three_is_the_reverse_twist_on_each_part ⟨1, 0, 0, 0⟩).1
  have h2 := the_worlds_knock_on_the_part_with_the_axis_is_the_twist (⟨1, 0, 0, 0⟩ : Num4)
  rw [h] at h1
  rw [h1] at h2
  simp [twistL, twistR] at h2

/-! ### 4. The tube form's squares -/

theorem round_a_turned_square_of_the_tube_form_the_links_add_to_one (a b c : ℤ) :
    tubeLinks 0 ⟨2 * a, 2 * b, c⟩ + tubeLinks 1 ⟨2 * a + 1, 2 * b, c⟩
      - tubeLinks 0 ⟨2 * a, 2 * b + 1, c⟩ - tubeLinks 1 ⟨2 * a, 2 * b, c⟩ = 1 := by
  have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  have e2 : (2 * a + 1) / 2 = a := by omega
  have e3 : (2 * b) % 2 = 0 := by omega
  simp only [tubeLinks, e1, e2, e3]
  simp

theorem round_the_square_one_along_the_first_axis_the_tube_forms_links_add_to_nought (a b c : ℤ) :
    tubeLinks 0 ⟨2 * a + 1, 2 * b, c⟩ + tubeLinks 1 ⟨2 * a + 2, 2 * b, c⟩
      - tubeLinks 0 ⟨2 * a + 1, 2 * b + 1, c⟩ - tubeLinks 1 ⟨2 * a + 1, 2 * b, c⟩ = 0 := by
  have e1 : (2 * a + 2 + 1) / 2 = a + 1 := by omega
  have e2 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  have e3 : (2 * b) % 2 = 0 := by omega
  simp only [tubeLinks, e1, e2, e3]
  simp

theorem round_a_square_one_along_the_second_axis_the_tube_forms_links_add_to_nought (x b c : ℤ) :
    tubeLinks 0 ⟨x, 2 * b + 1, c⟩ + tubeLinks 1 ⟨x + 1, 2 * b + 1, c⟩
      - tubeLinks 0 ⟨x, 2 * b + 2, c⟩ - tubeLinks 1 ⟨x, 2 * b + 1, c⟩ = 0 := by
  have e3 : (2 * b + 1) % 2 = 1 := by omega
  simp only [tubeLinks, e3]
  simp

/-! ### 5. The checkerboard's squares -/

theorem round_the_checkerboards_square_at_a_cells_corner_the_links_add_to_one (a b c : ℤ) :
    cbLinks 0 ⟨4 * a, 4 * b, c⟩ + cbLinks 1 ⟨4 * a + 1, 4 * b, c⟩
      - cbLinks 0 ⟨4 * a, 4 * b + 1, c⟩ - cbLinks 1 ⟨4 * a, 4 * b, c⟩ = 1 := by
  have e1 : (4 * a + 1) % 4 = 1 := by omega
  have e2 : (4 * a) % 4 = 0 := by omega
  have e3 : (4 * b) % 4 = 0 := by omega
  simp only [cbLinks, hcb, e1, e2, e3]
  simp

theorem round_the_checkerboards_square_two_along_the_first_axis_the_links_add_to_minus_one (a b c : ℤ) :
    cbLinks 0 ⟨4 * a + 2, 4 * b, c⟩ + cbLinks 1 ⟨4 * a + 3, 4 * b, c⟩
      - cbLinks 0 ⟨4 * a + 2, 4 * b + 1, c⟩ - cbLinks 1 ⟨4 * a + 2, 4 * b, c⟩ = -1 := by
  have e1 : (4 * a + 3) % 4 = 3 := by omega
  have e2 : (4 * a + 2) % 4 = 2 := by omega
  have e3 : (4 * b) % 4 = 0 := by omega
  simp only [cbLinks, hcb, e1, e2, e3]
  simp

theorem round_the_checkerboards_square_two_along_the_second_axis_the_links_add_to_minus_one (a b c : ℤ) :
    cbLinks 0 ⟨4 * a, 4 * b + 2, c⟩ + cbLinks 1 ⟨4 * a + 1, 4 * b + 2, c⟩
      - cbLinks 0 ⟨4 * a, 4 * b + 3, c⟩ - cbLinks 1 ⟨4 * a, 4 * b + 2, c⟩ = -1 := by
  have e1 : (4 * a + 1) % 4 = 1 := by omega
  have e2 : (4 * a) % 4 = 0 := by omega
  have e3 : (4 * b + 2) % 4 = 2 := by omega
  simp only [cbLinks, hcb, e1, e2, e3]
  simp

theorem round_the_checkerboards_square_two_along_both_axes_the_links_add_to_one (a b c : ℤ) :
    cbLinks 0 ⟨4 * a + 2, 4 * b + 2, c⟩ + cbLinks 1 ⟨4 * a + 3, 4 * b + 2, c⟩
      - cbLinks 0 ⟨4 * a + 2, 4 * b + 3, c⟩ - cbLinks 1 ⟨4 * a + 2, 4 * b + 2, c⟩ = 1 := by
  have e1 : (4 * a + 3) % 4 = 3 := by omega
  have e2 : (4 * a + 2) % 4 = 2 := by omega
  have e3 : (4 * b + 2) % 4 = 2 := by omega
  simp only [cbLinks, hcb, e1, e2, e3]
  simp

/-! ### 6. Together -/

theorem the_tube_forms_turned_squares_take_the_knock_once_and_the_checkerboards_half_reversed :
    (∀ a b c : ℤ, ∀ q : Num4,
      iPow (tubeLinks 0 ⟨2 * a, 2 * b, c⟩ + tubeLinks 1 ⟨2 * a + 1, 2 * b, c⟩
        - tubeLinks 0 ⟨2 * a, 2 * b + 1, c⟩ - tubeLinks 1 ⟨2 * a, 2 * b, c⟩) q = iTurn q) ∧
    (∀ a b c : ℤ, ∀ q : Num4,
      iPow (cbLinks 0 ⟨4 * a, 4 * b, c⟩ + cbLinks 1 ⟨4 * a + 1, 4 * b, c⟩
        - cbLinks 0 ⟨4 * a, 4 * b + 1, c⟩ - cbLinks 1 ⟨4 * a, 4 * b, c⟩) q = iTurn q) ∧
    (∀ a b c : ℤ, ∀ q : Num4,
      let s := cbLinks 0 ⟨4 * a + 2, 4 * b, c⟩ + cbLinks 1 ⟨4 * a + 3, 4 * b, c⟩
        - cbLinks 0 ⟨4 * a + 2, 4 * b + 1, c⟩ - cbLinks 1 ⟨4 * a + 2, 4 * b, c⟩
      ((iPow s q).r, (iPow s q).x) = twistR (q.r, q.x) ∧
      ((iPow s q).y, (iPow s q).z) = twistR (q.y, q.z)) ∧
    iPow 3 ⟨1, 0, 0, 0⟩ ≠ iTurn ⟨1, 0, 0, 0⟩ := by
  refine ⟨fun a b c q => ?_, fun a b c q => ?_, fun a b c q => ?_,
    the_reverse_twist_is_not_the_knock⟩
  · rw [round_a_turned_square_of_the_tube_form_the_links_add_to_one]; rfl
  · rw [round_the_checkerboards_square_at_a_cells_corner_the_links_add_to_one]; rfl
  · simp only
    rw [round_the_checkerboards_square_two_along_the_first_axis_the_links_add_to_minus_one,
      a_link_of_minus_one_is_a_link_of_three]
    exact a_link_of_three_is_the_reverse_twist_on_each_part q

end APFOccupant.StripCircuit.Grid

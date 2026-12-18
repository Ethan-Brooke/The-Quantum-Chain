/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_under_the_tube_form_H_across_the_tube_is_a_quarter_turn_about_it_read_of_what_is_held_it_gives_the_tied_pair_said_of_the_flux_alone_it_does_not
title: Under the tube form, H across the tube is a quarter turn about it. Read of what is held, H gives the tied pair
 at every place; said of the flux alone, it does not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 19:51: "Yes", to Sib's question "Shall I take P8 next and test whether record
 135's H gives the opposed side, or proves it can't?". Sib 575 section 3: the side opposed would follow from the
 occupant's record and either (a) isotropy or (b) stationarity, neither on file. Record 135 (b): every place alike
 under the grid's symmetries without mirror, typed by the master as H3 (APFOne.TubesInSpace).
status: theorems on supplied definitions: the master's tube form, turns, moves and H3 (APFOne.TubesInSpace), the
 tied pair and the mark of the pair's sides (APFPaper6), Sib's nextJ (Closet f8b239d), and this packet's moves and
 crossed control. Research under record 196; no count change.
statement: in words.
 1. A turn and move that keeps the tube form keeps the tube's axis, and keeps it the same way round. So no symmetry
    of the tube form takes the tube's axis to an axis across it: H, under the tube form, never relates them.
 2. Every turn and move that keeps the tube form and takes a place to the next place across the tube, along the
    first axis, is one of the two quarter turns about the tube's axis (turns 9 and 10). It sends the first axis to
    the second and the second to the first.
 3. The same for the next place along the second axis.
 4. Along the tube, the move alone, with no turn, keeps the tube form.
 5. (The derivation, on a reading.) Let a joint be held at every place. Suppose the occupant's record at every place:
    the joint is wholly opposed along the reading axis. Suppose H is read of what is held, as the joint met one
    place across the tube, read along the reading axis, being on the side the joint here is on along the next axis.
    Then at every place the joint is a multiple of the tied pair, and wholly opposed along all three axes.
 6. (H said of the flux alone does not.) The tube form meets H; the crossed control held at every place meets the
    occupant's record at every place; and it is at no place a multiple of the tied pair. It fails 5's reading: one
    place across the tube it is opposed along the reading axis, while here it is not opposed along the next.
note: What it shows. H as typed (H3) is said of the flux: it constrains no joint, so it cannot give the side opposed
 (6). Under the tube form its symmetries keep the tube's axis (1) and, across the tube, must turn a quarter about it
 (2, 3): so H, read of what is held, relates exactly the two axes across the tube, never the tube's axis. Isotropy
 along all three axes (Sib 575 (a)) therefore never comes from H. But two axes are enough (Sib 575 section 2,
 theorem 2), so H read of what is held gives the side opposed (5), provided the record's reading axis lies across
 the tube and the quarter turn about the tube acts on what a way holds as the corner between the two axes across it.
 That last is the converse direction of P8 (P8 says the corner's turn is about the axis square to both). Either
 sense of the quarter turn serves, by hand: reversing an axis exchanges both ways' headings together, which keeps
 the side. These are readings, named in 5's hypotheses; nothing here says they are on file. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMovesOnePlaceAcrossTheTubeAndAlongItAndTheCrossedControlAtEveryPlace
import Theorems.Thm_APFOne_in_space_K_closure_every_place_alike_and_one_odd_loop_square_give_the_quarter_turn_about_every_tube_so_one_tube_direction_and_the_tube_array_in_every_section
import Theorems.Thm_APFSib_the_tied_pair_is_the_only_joint_whose_side_of_the_mark_of_the_pair_is_the_same_along_all_three_axes_and_three_corners_turn_a_number_an_eighth

set_option autoImplicit false

namespace APFSib.TheSideAcrossTheTube

open APFOne.TubesInSpace APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

/-- 1. A symmetry of the tube form keeps the tube's axis, the same way round. -/
theorem a_symmetry_of_the_tube_form_keeps_the_tube_axis (r : Fin 24) (t : ℤ × ℤ × ℤ)
    (h : keeps3 tubeFlux r t) : axisImg r 2 = 2 ∧ sgnImg r 2 = 1 := by
  have h0 := h 2 (0, 0, 0)
  fin_cases r <;> simp [tubeFlux, axisImg, sgnImg, imgLower, rot, shiftImg, vadd3] at h0 ⊢ <;>
    (try split_ifs at h0) <;> revert h0 <;> decide

/-- 2. Across the tube, along the first axis, every symmetry of the tube form is a quarter turn about the tube. -/
theorem across_the_tube_along_the_first_axis_every_symmetry_is_a_quarter_turn_about_it
    (r : Fin 24) (t p : ℤ × ℤ × ℤ) (h : keeps3 tubeFlux r t) (hm : APFOne.TubesInSpace.act r t p = acrossX p) :
    (r = 9 ∨ r = 10) ∧ axisImg r 0 = 1 ∧ axisImg r 1 = 0 ∧ axisImg r 2 = 2 := by
  have k := a_symmetry_of_the_tube_form_keeps_the_tube_axis r t h
  have h0 := h 2 (0, 0, 0)
  obtain ⟨px, py, pz⟩ := p
  obtain ⟨tx, ty, tz⟩ := t
  have z01 : ((0 : ZMod 4) = 1) = False := by decide
  fin_cases r <;> simp [axisImg, sgnImg] at k ⊢ <;>
    simp [tubeFlux, imgLower, rot, shiftImg, vadd3, APFOne.TubesInSpace.act, acrossX, axisImg, sgnImg, z01] at h0 hm <;>
    omega

/-- 3. Across the tube, along the second axis, every symmetry of the tube form is a quarter turn about the tube. -/
theorem across_the_tube_along_the_second_axis_every_symmetry_is_a_quarter_turn_about_it
    (r : Fin 24) (t p : ℤ × ℤ × ℤ) (h : keeps3 tubeFlux r t) (hm : APFOne.TubesInSpace.act r t p = acrossY p) :
    (r = 9 ∨ r = 10) ∧ axisImg r 0 = 1 ∧ axisImg r 1 = 0 ∧ axisImg r 2 = 2 := by
  have k := a_symmetry_of_the_tube_form_keeps_the_tube_axis r t h
  have h0 := h 2 (0, 0, 0)
  obtain ⟨px, py, pz⟩ := p
  obtain ⟨tx, ty, tz⟩ := t
  have z01 : ((0 : ZMod 4) = 1) = False := by decide
  fin_cases r <;> simp [axisImg, sgnImg] at k ⊢ <;>
    simp [tubeFlux, imgLower, rot, shiftImg, vadd3, APFOne.TubesInSpace.act, acrossY, axisImg, sgnImg, z01] at h0 hm <;>
    omega

/-- 4. Along the tube, the move alone keeps the tube form. -/
theorem along_the_tube_the_move_alone_keeps_the_tube_form (p : ℤ × ℤ × ℤ) :
    keeps3 tubeFlux 0 (0, 0, 1) ∧ APFOne.TubesInSpace.act 0 (0, 0, 1) p = alongZ p := by
  refine ⟨tube_keeps_0 _ (by norm_num) (by norm_num), ?_⟩
  simp [APFOne.TubesInSpace.act, rot, vadd3, alongZ]

/-- 5. Read of what is held, H across the tube gives the tied pair at every place. -/
theorem read_of_what_is_held_H_across_the_tube_gives_the_tied_pair_at_every_place
    (Ψ : ℤ × ℤ × ℤ → Joint2)
    (hrec : ∀ p, gainPair true (Ψ p) = zeroJ)
    (hacross : ∀ p, gainPair true (Ψ (acrossX p)) = zeroJ ↔ gainPair true (nextJ (Ψ p)) = zeroJ)
    (p : ℤ × ℤ × ℤ) :
    (∃ c1 c2 : ℤ, Ψ p = jcmul c1 c2 singlet) ∧
      gainPair true (Ψ p) = zeroJ ∧ gainPair true (nextJ (Ψ p)) = zeroJ ∧
      gainPair true (nextJ (nextJ (Ψ p))) = zeroJ := by
  have h2 : gainPair true (nextJ (Ψ p)) = zeroJ := (hacross p).1 (hrec _)
  obtain ⟨c1, c2, hc⟩ := (wholly_opposed_along_two_axes_iff_a_multiple_of_the_tied_pair (Ψ p)).1 ⟨hrec p, h2⟩
  refine ⟨⟨c1, c2, hc⟩, hrec p, h2, ?_⟩
  rw [hc]
  simp [nextJ, jcmul, singlet, cmul, APFPaper6.MarkWorld.relay, gainPair, zeroJ]

/-- 6. Said of the flux alone, H does not give the tied pair: the crossed control at every place. -/
theorem said_of_the_flux_alone_H_does_not_give_the_tied_pair :
    H3 tubeFlux ∧ (∀ p, gainPair true (crossedEverywhere p) = zeroJ) ∧
      (∀ p, ¬ ∃ c1 c2 : ℤ, crossedEverywhere p = jcmul c1 c2 singlet) ∧
      (∀ p, gainPair true (crossedEverywhere (acrossX p)) = zeroJ ∧
        gainPair true (nextJ (crossedEverywhere p)) ≠ zeroJ) := by
  refine ⟨the_tube_form_meets_H3, fun p => ?_, fun p => ?_, fun p => ⟨?_, ?_⟩⟩
  · simp [crossedEverywhere, gainPair, zeroJ]
  · rintro ⟨c1, c2, hc⟩
    simp [crossedEverywhere, jcmul, singlet, cmul] at hc
    omega
  · simp [crossedEverywhere, gainPair, zeroJ]
  · simp [crossedEverywhere, nextJ, APFPaper6.MarkWorld.relay, gainPair, zeroJ]

end APFSib.TheSideAcrossTheTube

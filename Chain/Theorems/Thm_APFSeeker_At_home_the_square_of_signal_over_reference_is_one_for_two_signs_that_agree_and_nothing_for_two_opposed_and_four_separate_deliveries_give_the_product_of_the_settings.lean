/-
name: APFSeeker_At_home_the_square_of_signal_over_reference_is_one_for_two_signs_that_agree_and_nothing_for_two_opposed_and_four_separate_deliveries_give_the_product_of_the_settings
title: At home the square of signal over reference is one for two signs that agree and nothing for two opposed, and four separate deliveries give the product of the settings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. signal, squared, bit, tableTest: from the components at home.
 2. subtractControls: with one seat empty, the other, and both.
note: P11 stays counted. No division or squaring is said to be done by a word. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheSquareOfTheSignalOverTheReference
import Theorems.Thm_APFSeeker_On_two_present_signs_a_making_at_home_runs_at_six_units_exactly_when_they_agree_and_the_reread_of_one_port_at_five_units_exactly_when_they_are_opposed
import Definitions.Def_APFSeeker_TwoPresentSignsAndTheTwoQuestionsOfThem

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open UnitSeats096 (Seat index)

open UnitInlet096 (selected readPort)

open UnitReturn096 (fees twice)

open UnitTests096 (ask)

open UnitSeats096 (val)

theorem signal (a b : Seat) :
    ((twice (index a b)).1.2 site site).1.x = 64*(val a + val b) ∧
    ((twice (index a b)).1.2 site site).2.r = -128 := by
  rw [UnitInlet096.output]
  simp [TwoWaysGrid.onlyAtJ,UnitReturn096.final]

theorem squared (a b : Seat) :
    intensity a b = (((val a : ℝ) + (val b : ℝ))/2)^2 := by
  simp only [intensity,ratio,(signal a b).1,(signal a b).2]
  push_cast
  ring

/-- A separate delivery for each of the four settings, including the three controls. -/
theorem subtractControls (a b : Seat) :
    2 * (intensity a b + intensity 1 1 - intensity a 1 - intensity 1 b) =
      (val a : ℝ) * (val b : ℝ) := by
  have e : val 1 = 0 := by decide
  simp only [squared,e,Int.cast_zero]
  ring

theorem bit (x y : Bool) :
    intensity (seat x) (seat y) = if y=x then 1 else 0 := by
  have hi : val (seat true) = 1 := by decide
  have lo : val (seat false) = -1 := by decide
  rw [squared]
  cases x <;> cases y <;> norm_num [hi,lo]

theorem tableTest (x y : Bool) (C : NNReal) (h : 5 ≤ cap C gTwo) :
    intensity (seat x) (seat y) = 1 ↔
      ∃ j : Fin 5, j ≠ 2 ∧
        InClass C gTwo source ⟨_,(startPair x y).append (readPort j)⟩ := by
  have seen (j : Fin 5) :
      InClass C gTwo source ⟨_,(startPair x y).append (readPort j)⟩ ↔ total x y = j :=
    (UnitInlet096.reread (seat x) (seat y) j C).trans (and_iff_left h)
  simp only [bit,seen]
  rw [show (∃ j : Fin 5, j ≠ 2 ∧ total x y = j) ↔ total x y ≠ 2 from
    ⟨by rintro ⟨j,d,eq⟩; exact eq.symm ▸ d, fun d => ⟨_,d,rfl⟩⟩]
  by_cases e : y=x
  · subst y; simp [zero]
  · simp [e,zero,Ne.symm e]

end Seeker.Link371

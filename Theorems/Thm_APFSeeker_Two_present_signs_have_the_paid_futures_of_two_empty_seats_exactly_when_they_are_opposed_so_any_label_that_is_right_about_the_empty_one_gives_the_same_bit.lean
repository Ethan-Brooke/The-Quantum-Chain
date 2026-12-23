/-
name: APFSeeker_Two_present_signs_have_the_paid_futures_of_two_empty_seats_exactly_when_they_are_opposed_so_any_label_that_is_right_about_the_empty_one_gives_the_same_bit
title: Two present signs have the paid futures of two empty seats exactly when they are opposed, so any label that is right about the empty one gives the same bit
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. cancel, detected: over all paid words, from the point after the merge.
 2. anyLabel: no value is prescribed for a label.
note: P11 stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AlikeWithTheEmptyControlInEveryPaidWord
import Theorems.Thm_APFSeeker_At_home_the_square_of_signal_over_reference_is_one_for_two_signs_that_agree_and_nothing_for_two_opposed_and_four_separate_deliveries_give_the_product_of_the_settings
import Definitions.Def_APFSeeker_TheSquareOfTheSignalOverTheReference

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

open scoped Classical

variable (C : NNReal) (h : 5 ≤ cap C gTwo)

include h

theorem cancel (x y : Bool) : silent C (seat x) (seat y) ↔ x ≠ y := by
  rw [silent,UnitInlet096.allTests _ _ _ _ C h]
  cases x <;> cases y <;> decide

theorem detected (x y : Bool) : pulse C x y = intensity (seat x) (seat y) ∧
    (pulse C x y = 1 ↔ ∃ j : Fin 5, j ≠ 2 ∧
      InClass C gTwo source ⟨_,(startPair x y).append (readPort j)⟩) ∧
    (pulse C x y = 0 ↔ InClass C gTwo source ⟨_,(startPair x y).append (readPort 2)⟩) := by
  have e : pulse C x y = intensity (seat x) (seat y) := by
    rw [pulse, cancel C h,bit]
    cases x <;> cases y <;> simp
  refine ⟨e,e ▸ tableTest x y C h,?_⟩
  rw [pulse,cancel C h,startPair,UnitInlet096.reread,and_iff_left h]
  change _ ↔ total x y = 2
  rw [zero]
  split <;> simp_all

/-- No values are prescribed for a label. It need only get comparisons with
the empty control right. In particular this applies to a complete profile code. -/
theorem anyLabel {α : Type} (code : Seat → Seat → α)
    (faithful : ∀ a b, code a b = code 1 1 ↔ silent C a b) (x y : Bool) :
    (if code (seat x) (seat y) = code 1 1 then (0:ℝ) else 1) =
      intensity (seat x) (seat y) := by
  rw [← (detected C h x y).1,pulse]
  simp only [faithful]

end Seeker.Link371

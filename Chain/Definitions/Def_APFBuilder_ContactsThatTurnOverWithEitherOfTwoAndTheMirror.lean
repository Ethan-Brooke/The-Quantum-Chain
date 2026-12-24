/-
name: APFBuilder_ContactsThatTurnOverWithEitherOfTwoAndTheMirror
title: Contacts that turn over with either of two and the mirror
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, any contact in the place of Void 039s (Closet builder/650), 23 December 2026, 14:43. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: Turns, ofFour, mirror, sideBySide. And two questions asked side by side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AContactThatDrawsAnyYesOrNoOfTwoStandsAndTheRunWithIt
import Definitions.Def_APFVoid_TheTwoSignedCountsOfAFamily
import Definitions.Def_APFSib_WhoseRingItIs
import Theorems.Thm_APFBuilder_With_any_yes_or_no_of_how_the_two_stand_drawn_by_one_free_wire_in_the_place_of_Voids_contact_the_run_costs_three_units_and_one_finished_room_goes_with_one_answer
import Theorems.Thm_APFVoid_The_answer_is_a_fixed_form_of_the_two_signed_counts_of_each_family_and_two_reference_trials_tell_exactly_what_all_partners_together_can_tell
import Theorems.Thm_APFSib_If_each_ring_is_the_ones_or_the_others_or_both_of_theirs_or_nobodys_and_that_does_not_change_and_what_is_read_of_each_adds_and_cancels_then_P10s_two_sentences_follow

set_option autoImplicit false

noncomputable section

namespace APFBuilder.WhatTheLawsLeave650

open APFOne Astra

open APFPaper1.Continuation

open OccupiedFlight (charge)

open EmissionMultiplicity (source)

open Seeker.Dispatch (keys Room)

open TwoInputs096 (Phase Pair lamp)

open JointReading096 (Family grid)

open JointCounts096 (R I)

open APFBuilder.AnyContact650

/-- it turns over when either of the two is turned over -/
def Turns (f : Pair → Bool) : Prop := ∀ x y, f (x+2,y) = !f (x,y) ∧ f (x,y+2) = !f (x,y)

/-- the contact with these four answers: neither moved, the first one step on, the second, both -/
def ofFour (p q r s : Bool) : Pair → Bool := fun u =>
  let base := if u.1.val % 2 = 0 then (if u.2.val % 2 = 0 then p else r) else (if u.2.val % 2 = 0 then q else s)
  xor (xor base (decide (2 ≤ u.1.val))) (decide (2 ≤ u.2.val))

/-- **the mirror:** Void's answer with the second counted backward -/
def mirror : Pair → Bool := fun u => lamp (u.1,-u.2)

/-- each of the two asked a yes or no of its own, and the two answers compared -/
def sideBySide : Pair → Bool := fun u => (u.1 = 0 ∨ u.1 = 3) = (u.2 = 0 ∨ u.2 = 3)

variable (f : Pair → Bool) (C : NNReal) (ok : 4 ≤ cap C gTwo) (n m : ℕ)

include ok

end APFBuilder.WhatTheLawsLeave650

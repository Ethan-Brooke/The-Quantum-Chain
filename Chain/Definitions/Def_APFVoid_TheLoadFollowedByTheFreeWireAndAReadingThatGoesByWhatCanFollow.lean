/-
name: APFVoid_TheLoadFollowedByTheFreeWireAndAReadingThatGoesByWhatCanFollow
title: The load followed by the free wire and a reading that goes by what can follow
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: erase, state, rem, Visible. And the load followed by the usual clearing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoListedMarksReadMarkedAndTheTwoAddressesOfTheList
import Definitions.Def_APFVoid_AWireThatKeepsBothListedMarksAndSetsTheInnerOnes
import Theorems.Thm_APFVoid_After_the_loading_run_both_listed_marks_read_marked_and_the_usual_clearing_pays_for_just_those_two_so_clearing_after_the_run_adds_nothing_to_its_three_units
import Theorems.Thm_APFVoid_One_fixed_wire_copies_both_listed_marks_as_they_are_and_may_still_set_every_inner_mark_and_since_neither_side_can_ever_change_under_it_nothing_is_paid

set_option autoImplicit false

noncomputable section

namespace Astra.Unsaved096

open APFPaper1.Continuation APFOne LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open Once096 (live launch)

open JointReading096 (Family finalRoom)

open Written096 (markedHere three drawn initial)

open Shield096 (run out clear)

def erase (a b : Family) := (launch a b).append (run clear)

def state (a b : Family) := out clear (live a b)

def rem (a b : Family) := (launch a b).append HeldRoute096.clean

def Visible (C : NNReal) {X : Type} (F : Room → X) : Prop :=
  ∀ s t, Seeker.Cells151.residual C s=Seeker.Cells151.residual C t → F s=F t

end Astra.Unsaved096

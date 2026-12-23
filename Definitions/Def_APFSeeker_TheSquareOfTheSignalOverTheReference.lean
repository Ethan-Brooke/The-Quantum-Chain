/-
name: APFSeeker_TheSquareOfTheSignalOverTheReference
title: The square of the signal over the reference
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: ratio, intensity. Read of the reached field.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Real.Basic
import Definitions.Def_APFSeeker_TwoPresentSignsAndTheTwoQuestionsOfThem
import Theorems.Thm_APFSeeker_On_two_present_signs_a_making_at_home_runs_at_six_units_exactly_when_they_agree_and_the_reread_of_one_port_at_five_units_exactly_when_they_are_opposed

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

/-- Use the actual components at home. This ratio is a mathematical statistic. -/
def ratio (z : Room) : ℝ :=
  let u := z.1.2 site site
  ((u.1.x : ℝ) / (u.2.r : ℝ))^2

def intensity (a b : Seat) := ratio (twice (index a b))

end Seeker.Link371

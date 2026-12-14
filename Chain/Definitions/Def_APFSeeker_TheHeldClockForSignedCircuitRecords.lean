/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheHeldClockForSignedCircuitRecords
title: Held clock in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, HeldClock140.lean and its original source and build records.
statement: Defines held clock data for signed circuit records, in the original packet's stated domain.
-/
import Definitions.Def_APFPaper5_K2_UnderRecord145AHoldIsTheKnocksMomentsSuperposedOnAPlacesTwoOutputsTheClocksTwoMomentsTheirCarryAndNumber
import Theorems.Thm_APFOccupant_a_pair_of_marks_tells_a_held_rings_four_states_apart_exactly_when_it_takes_one_of_marks_2_and_3_and_one_of_marks_6_and_7_so_its_ways_are_forced_up_to_crossing

set_option autoImplicit false

namespace Seeker.HeldClock140

open APFPaper5.K1.SideAndRing (held)

open APFOccupant.HeldRing (forall_held)

open APFPaper5.K2.RunOfKnocks APFPaper5.K2.Record145 APFOriented

abbrev Ring := APFPaper5.K1.SideAndRing.St

def now (r : Ring) : Bool × Bool := (r.2 3, r.2 7)

def other (r : Ring) : Bool × Bool := (r.2 2, r.2 6)

def reading (a : Bool × Bool) : GaussianInt :=
  ⟨APFMark.Inside.signZ a.1, APFMark.Inside.signZ a.2⟩

end Seeker.HeldClock140

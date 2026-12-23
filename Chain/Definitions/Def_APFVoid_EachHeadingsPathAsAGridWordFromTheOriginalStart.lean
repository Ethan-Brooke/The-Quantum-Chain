/-
name: APFVoid_EachHeadingsPathAsAGridWordFromTheOriginalStart
title: Each heading's path as a grid word from the original start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. steps, leg, selectPort, gridWord, original: the hops, and the word. selected, records: its column, and what it keeps.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_B29b_in_the_one_world_a_hop_of_either_way_beside_the_marks_runs_as_on_the_tied_grid_and_leaves_the_marks_and_from_the_occupant_at_gTwo_every_first_hop_runs
import Definitions.Def_APFVoid_TheTwelveHopPathOfEachHeadingBetweenTheTwoPortsAndTheirSumAsAFieldMap
import Theorems.Thm_APFVoid_two_grid_words_of_twelve_hops_one_for_each_heading_added_carry_the_whole_joint_from_one_port_to_the_other

set_option autoImplicit false

namespace Astra.WordBranches093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ onlyAtJ)

open APFOne.TicksBeforePair (site)

open Seeker.Ports093 (port93)

open TiedHops APFSib.MobiusOccupant.JointRuns

open WordTransport093 (headings branch)

open PortFlight093 (seed)

def steps (d h : Bool) := (headings d h).map (fun s => (false,s))

def leg (d h : Bool) := jointRunWord gTwo.1 (site,port93 d) (steps d h)

def selectPort (d h : Bool) := TiedGrid.Fr.mk gTwo.1 false (port93 d) h

def gridWord (d h : Bool) : Word TiedGrid.Fr gTwo.1 (leg d h).1 :=
  .cons (selectPort d h) (leg d h).2

def original (d h : Bool) := liftGrid gTwo.2 (gridWord d h)

def selected (h : Bool) := TwoWays.gainSecond h (seed site (port93 false))

noncomputable def records (d h : Bool) :=
  keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag gTwo (original d h)

end Astra.WordBranches093

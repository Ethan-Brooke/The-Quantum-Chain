/-
name: APFVoid_AChoiceOfTheNextMeetingFromTheMarksAsTheyStand
title: A choice of the next meeting from the marks as they stand
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: firstOpen, lastOpen, acceptable, now, Follows. No clock and no name of a member is used.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneLoadingPassAndThenTheTrials
import Theorems.Thm_APFVoid_With_the_members_brought_up_once_and_no_list_kept_outside_the_run_meets_each_pair_once_and_ends_in_the_same_room_at_the_same_three_units_as_before

set_option autoImplicit false

noncomputable section

namespace Astra.LocalChoice096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (grid finalRoom Family)

open Line096 Crossings096 LineWire096 Once096 Complete096

open Edge

/-- An optional fixed priority rule. Selection uses directions only.
    No member values, indices in an input family, or clock are consulted. -/
def firstOpen (t : Line) := if enabled t ab then ab else if enabled t bc then bc else cd

def lastOpen (t : Line) := if enabled t cd then cd else if enabled t bc then bc else ab

def acceptable (f : Line → Edge) := ∀ t, stop t ≠ true → enabled t (f t)=true

def now (t : Line) (i : Edge) : Try := (i,arm (obs (pair t i)))

/-- Lists below witness the trace retrospectively. The decision occurs
    at the current state, even if an arbitrary prefix preceded this cut. -/
inductive Follows (f : Line → Edge) : Line → List Try → Prop
  | halt (t) : stop t=true → Follows f t []
  | go (t) {xs} : stop t ≠ true → Follows f (swap t (f t)) xs →
      Follows f t (now t (f t)::xs)

end Astra.LocalChoice096

/-
name: APFVoid_TheHistoryOfForwardVisitsOnlyAndOfTurnedVisitsOnlyAtEachLength
title: The history of forward visits only and of turned visits only at each length
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pos, neg, edge. And a history on either edge.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneHistoryCarriedToAnotherByMoreVisitsAndAChangeOfHistoriesThatFollowsIt
import Theorems.Thm_APFVoid_More_visits_carry_one_history_to_another_exactly_when_neither_its_length_with_the_excess_nor_its_length_less_it_falls_and_a_change_with_undoing_that_keeps_it_keeps_length

set_option autoImplicit false

noncomputable section

namespace Astra.Edge047

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open Reach047 (can cone back along inverse reflect width)

def pos (n : ℕ) := stretch n n

def neg (n : ℕ) := rev (pos n)

def edge (p : Tape) :=
  ∀ r s : Tape, r.length=1 → s.length=1 → can r p → can s p → atEnd r=atEnd s

variable {F G : Tape → Tape} (h : along F) (k : along G) (u : inverse F G) (v : inverse G F)

include h k u v

end Astra.Edge047

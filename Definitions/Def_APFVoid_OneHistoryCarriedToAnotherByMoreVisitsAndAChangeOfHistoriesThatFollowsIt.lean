/-
name: APFVoid_OneHistoryCarriedToAnotherByMoreVisitsAndAChangeOfHistoriesThatFollowsIt
title: One history carried to another by more visits and a change of histories that follows it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: can, respects, follows, along, inverse. With a change that undoes another.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheClassOfAWordUnderEveryPaidContinuationOfItsWholeHistoryAndAHistoryCutInTwo
import Theorems.Thm_APFVoid_Moving_an_unrecorded_cut_in_one_history_of_visits_leaves_the_same_word_and_so_every_paid_test_alike_and_a_relabelling_of_whole_readings_done_to_each_part_need_not

set_option autoImplicit false

noncomputable section

namespace Astra.Reach047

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

/-- Appending zero or more actual contacts on the live data, then
    closing to test whether the desired paid futures have been reached. -/
def can (p q : Tape) := ∃ t : Tape, atEnd (t++p)=atEnd q

def respects (F : Tape → Tape) := ∀ p q, atEnd p=atEnd q → atEnd (F p)=atEnd (F q)

def follows (F : Tape → Tape) := ∀ (p : Tape) (i : Tap), can (F p) (F (i::p))

def along (F : Tape → Tape) := ∀ p q, can p q → can (F p) (F q)

def inverse (F G : Tape → Tape) := ∀ p, atEnd (G (F p))=atEnd p

end Astra.Reach047

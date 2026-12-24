/-
name: APFVoid_TheClassOfAWordUnderEveryPaidContinuationOfItsWholeHistoryAndAHistoryCutInTwo
title: The class of a word under every paid continuation of its whole history and a history cut in two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: profile, point, atEnd, divided. By B01, with the prefix spent.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheReplyThatLeavesOutVacantVisitsAndTheReplyThatDoublesEveryVisit
import Definitions.Def_APFVoid_TheRelabellingOfEveryWordByItsLengthAndItsSignedExcess
import Theorems.Thm_APFVoid_A_vacant_visit_reaches_six_on_the_reference_where_no_visit_reaches_two_and_leaving_out_the_vacant_visits_or_doubling_every_visit_each_breaks_one_of_the_two_conditions
import Theorems.Thm_APFVoid_A_relabelling_of_every_word_that_undoes_itself_keeps_every_cancelling_of_two_parts_at_all_lengths_and_still_brings_one_visit_to_two_rounds_so_these_do_not_settle_it

set_option autoImplicit false

noncomputable section

namespace Astra.Divide047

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

def profile (C : NNReal) (w : W) (q : WordFrom Fr gTwo) : Prop :=
  match q with | ⟨g,v⟩ => InClass C gTwo source ⟨g,w.append v⟩

def point (C : NNReal) (w : W) := physicalClass (profile C) w

def atEnd (p : Tape) := point 2 (done p)

def divided (p q : Tape) := (play q).append (suffix p)

end Astra.Divide047

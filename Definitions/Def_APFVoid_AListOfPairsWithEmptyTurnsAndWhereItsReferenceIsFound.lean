/-
name: APFVoid_AListOfPairsWithEmptyTurnsAndWhereItsReferenceIsFound
title: A list of pairs with empty turns and where its reference is found
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Plan, active, send, score, reference, port. And the places it is read at.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheAnswerOfARunAtOneOfTheFourSettingsAndTwoFullRounds
import Theorems.Thm_APFVoid_If_the_same_pairs_are_met_whatever_the_phases_then_the_three_cancellations_hold_exactly_when_all_four_pairs_are_met_equally_often_and_an_answer_not_nought_shuts_out_never

set_option autoImplicit false

noncomputable section

namespace Astra.Width096

open APFPaper1.Continuation APFOne

open FourChecks096 (Site Trace a b c d allOnce)

open JointReading096 (observations measured)

open JointFlight096 (Slot code)

open Diagonal096 (slots finished)

open EmissionMultiplicity (source)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

abbrev Plan := List (Option Site)

def active (p : Plan) : Trace := p.filterMap id

def send (p : Plan) (m : Site) : List Slot := p.map fun j => j.map (FourChecks096.reverseAt m)

def score (C : NNReal) (p : Plan) (m : Site) := measured C (send p m)

def reference (C : NNReal) (p : Plan) := observations C (send p a) true

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

/-- Reference questions on the actual load, with no external list consulted
    after execution. The cap includes the entire launch. -/
def port (C : NNReal) (t : Trace) : Set ℕ :=
  {n | ∃ q, InClass C gTwo source ⟨gTwo,(finished t [0,0] [0,0]).append
    (.single (probe true (diagonal (n:ℤ)) q))⟩}

end Astra.Width096

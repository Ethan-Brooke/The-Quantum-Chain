/-
name: APFVoid_TheAnswerOfARunAtOneOfTheFourSettingsAndTwoFullRounds
title: The answer of a run at one of the four settings and two full rounds
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: test, two. For any finite list of pairs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunThroughAListOfPairsToTheEndAndTheTwoStraightPairsTwice
import Theorems.Thm_APFVoid_Meeting_only_the_two_straight_pairs_each_twice_gives_an_answer_that_every_member_changes_when_it_is_reversed_and_still_leaves_the_two_crossed_pairs_unmet

set_option autoImplicit false

noncomputable section

namespace Astra.Rounds096

open APFPaper1.Continuation APFOne

open FourChecks096 (Site Trace a b c d mark allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family measured unit)

open Diagonal096 (slots finished)

open EmissionMultiplicity (source)

def test (C : NNReal) (t : Trace) (i : Site) :=
  measured C (slots t [0,if i.1 then 2 else 0] [0,if i.2 then 2 else 0])

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

def two : Trace := [a,b,c,d,a,b,c,d]

end Astra.Rounds096

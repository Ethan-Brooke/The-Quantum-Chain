/-
name: APFVoid_WhenAReadingOfPairsHasAStepWhoseSquareIsTheHalfTurn
title: When a reading of pairs has a step whose square is the half turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 hasStep: some map keeps to the readings of pairs, and done twice gives the reading of the pair turned half round.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFVoid_SixPairsInThreeSwapsAndTheArrayOfEach
import Definitions.Def_APFVoid_TheMembersKnockedAnyNumberOfTimesBeforeTheKeeper
import Theorems.Thm_APFVoid_a_step_on_the_readings_of_pairs_that_done_twice_is_a_members_half_turn_makes_the_two_members_turns_read_alike
import Theorems.Thm_APFVoid_the_two_members_knocks_may_be_done_after_the_keeper_by_one_fixed_wire_at_the_same_bill_with_every_later_run_alike

set_option autoImplicit false

namespace Astra.DeliveredSquare316

open APFSib.JointSheets Astra.ExchangeMates316 Seeker.Keep233

/-- Abstract output step on the range of individually reached pairs. It is
    unconstrained outside that range. -/
def hasStep {Y : Type*} (R : JointM → Y) :=
  ∃ T : Y → Y, (∀ a b, ∃ c d, T (R (rawPair a b))=R (rawPair c d)) ∧
    ∀ a b, T (T (R (rawPair a b)))=R (-(rawPair a b))

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Knock132

open Seeker.Meet317 (Local raw)

open Astra.KnockAfterKeeper316

end Astra.DeliveredSquare316

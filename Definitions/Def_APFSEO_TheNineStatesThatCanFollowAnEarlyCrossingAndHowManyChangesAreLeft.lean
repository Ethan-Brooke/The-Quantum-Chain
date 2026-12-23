/-
name: APFSEO_TheNineStatesThatCanFollowAnEarlyCrossingAndHowManyChangesAreLeft
title: The nine states that can follow an early crossing and how many changes are left
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "The seed of time" (Closet apf-seo/seed-of-time-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: early, g, left. From one early state.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_the_turns_of_a_knock_come_in_one_forced_order_and_between_two_rings_side_by_side_no_order_is_fixed_every_run_keeps_each_rings_own_order_and_all_runs_end_alike
import Definitions.Def_APFSEO_OneUnstableGateAndARuleThatCrossesTheInputOnlyWhenOneResponseOpens
import Theorems.Thm_APFSEO_If_at_most_one_gate_is_unstable_crossing_the_input_opens_one_single_response_exactly_when_the_ring_is_settled_and_a_ring_that_crosses_only_then_takes_a_knock_in_five_steps

set_option autoImplicit false

namespace SeedOfTime

open LawsOfForm OwnMotion CompletionStudy

open APFPaper5.K1.SideAndRing (held St)

open APFSib.E4AsWritten (TurnsSome)

open APFSib.OrderWithNoClock

/-- The drive has crossed back immediately after the third change, with
    the original drive now fixed. The table gives the possible gate states. -/
def early : St := CompletionStudy.flip (pulse 3 z0)

def g : Fin 9 → Gates := ![
  ![true,false,false,true,false,true,true,false],
  ![false,false,false,true,false,false,true,false],
  ![false,false,false,true,false,true,true,false],
  ![true,false,false,true,false,false,true,false],
  ![false,true,false,true,false,false,true,false],
  ![false,true,false,true,false,true,true,false],
  ![false,true,false,true,false,false,false,false],
  ![false,true,false,true,false,true,false,false],
  ![false,true,false,true,false,false,false,true]]

def left : Fin 9 → ℕ := ![5,3,4,4,2,3,1,2,0]

end SeedOfTime

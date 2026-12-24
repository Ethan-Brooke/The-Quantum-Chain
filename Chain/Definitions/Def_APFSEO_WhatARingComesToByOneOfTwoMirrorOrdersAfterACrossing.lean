/-
name: APFSEO_WhatARingComesToByOneOfTwoMirrorOrdersAfterACrossing
title: What a ring comes to by one of two mirror orders after a crossing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: returnedBy, faithful, agreeHere, canUndo. And whether two opposite starts are still apart.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_SevenRefreshesAndTheirMirrorAndWhatTheThirdMarkReadsAfterEach
import Definitions.Def_APFSEO_TwoCrossingsTwoChangesApartAndThenFiveRounds
import Theorems.Thm_APFSeeker_On_a_reached_history_a_crossing_is_safe_exactly_when_it_wakes_the_ring_and_two_fixed_mirror_orders_of_seven_refreshes_end_with_the_same_third_mark
import Theorems.Thm_APFSEO_A_timing_that_does_the_same_at_every_use_undoes_itself_in_two_and_makes_the_third_mark_re_enter_can_still_fail_the_two_orders_so_re_entry_of_a_mark_is_not_enough

set_option autoImplicit false

namespace OneStep

open PhaseRetention

open Blank362 (checkEnd schedule Selection read3)

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- One more drive crossing, then the indicated seven refreshes. -/
def returnedBy (b : Bool) (x : St) := checkEnd b (CompletionStudy.flip x)

def faithful (b : Bool) (x : St) := returnedBy b x ≠ returnedBy b (twin x)

def agreeHere (x : St) := returnedBy false x = returnedBy true x

/-- A precursor which loses the distinction cannot be undone on the pair,
    even if its proposed inverse is otherwise unrestricted. -/
def canUndo (b : Bool) (x : St) :=
  ∃ f : St → St, f (returnedBy b x) = x ∧ f (returnedBy b (twin x)) = twin x

end OneStep

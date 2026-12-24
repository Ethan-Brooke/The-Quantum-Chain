/-
name: APFSEO_TwoOppositeStartsThatNoTwoRunsBringTogether
title: Two opposite starts that no two runs bring together
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: apart, recoverable. And one reading that tells them apart.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoFixedListsOfGatesToRefresh
import Theorems.Thm_APFSEO_Two_fixed_orders_of_refreshing_tell_whether_a_crossing_is_safe_for_it_is_so_exactly_when_two_starts_half_a_turn_apart_are_still_apart_after_either_order

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- No common state even when the two trials use different update orders,
    have different lengths, and stop mid-response. -/
def apart (x : St) :=
  ∀ (n j : ℕ) (v : Gates), Path x n v → Path (twin x) j v → False

/-- One Boolean reading of the gate values distinguishes the two origins
    at every cut. The reading may depend on the initial pair. -/
def recoverable (x : St) := ∃ read : Gates → Bool,
  (∀ n v, Path x n v → read v = true) ∧
  (∀ j v, Path (twin x) j v → read v = false)

end PhaseRetention

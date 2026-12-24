/-
name: APFSEO_ACrossingThatWakesAnInputGateAndPassesTheTwoOrders
title: A crossing that wakes an input gate and passes the two orders
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: uptake, (an instance), permits, (an instance), Motion. And the histories made so.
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

/-- The incoming crossing makes a previously quiet input gate want to
    change. Only gates zero and four read the drive directly. -/
def uptake (x : St) : Prop :=
  ∃ i : Fin 8, (i = 0 ∨ i = 4) ∧ eightStep x.1 x.2 i = x.2 i ∧
    eightStep (!x.1) x.2 i ≠ x.2 i

instance (x : St) : Decidable (uptake x) := by unfold uptake; infer_instance

def permits (x : St) : Prop := uptake x ∧ passes (CompletionStudy.flip x)

instance (x : St) : Decidable (permits x) := by unfold permits; infer_instance

/-- No progress flag, target, clock, termination, phase increment, or
    specified order of local updates occurs in these rules. -/
inductive Motion (u : St) : ℕ → St → Prop where
  | start : held u → Motion u 0 u
  | gate {n : ℕ} {x : St} {v : Gates} :
      Motion u n x → TurnsSome x.1 x.2 v → Motion u n (x.1,v)
  | cross {n : ℕ} {x : St} :
      Motion u n x → permits x → Motion u (n+1) (CompletionStudy.flip x)

end PhaseRetention

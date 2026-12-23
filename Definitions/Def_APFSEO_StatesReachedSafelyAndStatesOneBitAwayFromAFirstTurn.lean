/-
name: APFSEO_StatesReachedSafelyAndStatesOneBitAwayFromAFirstTurn
title: States reached safely and states one bit away from a first turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: reached, near, senses, pins, damage. And which bits are enough.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoTablesOfTrialsByHowFarEachRingHasGone
import Definitions.Def_APFSEO_TheGuardedContactAsARuleAndAsAWire
import Theorems.Thm_APFSEO_With_all_else_fixed_one_more_gate_change_on_the_first_ring_decides_whether_the_end_of_the_second_goes_by_the_order_of_its_own_changes
import Theorems.Thm_APFSEO_With_both_comparisons_built_in_the_contact_crosses_a_ring_only_when_it_is_ready_so_each_such_crossing_is_one_knock_more_and_one_hidden_gate_can_switch_it_on_or_off

set_option autoImplicit false

namespace ContactStudy

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open Blank362 (pick)

def reached (x : St) := ∃ u n, Motion u n x

def near (x : St) := ∃ u, held u ∧ ∃ k : ℕ, k ≤ 4 ∧ ∃ i : Fin 9,
  ∀ j, j ≠ i → CompletionStudy.bit (pulse k u) j = CompletionStudy.bit x j

/-- Fixed raw coordinates. The decision procedure on these coordinates is arbitrary. -/
def senses (P : St → Prop) (T : Finset (Fin 9)) :=
  ∀ a b, P a → P b → (∀ i ∈ T, CompletionStudy.bit a i = CompletionStudy.bit b i) →
    (receptive a ↔ receptive b)

def pins : Finset (Fin 9) := {0,3,4,7,8}

def damage (x : St) (i : Fin 9) : St :=
  (if i = 0 then !x.1 else x.1,fun j => if i = j.succ then !x.2 j else x.2 j)

end ContactStudy

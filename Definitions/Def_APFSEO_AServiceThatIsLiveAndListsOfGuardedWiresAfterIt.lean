/-
name: APFSEO_AServiceThatIsLiveAndListsOfGuardedWiresAfterIt
title: A service that is live and lists of guarded wires after it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Active, appendW, actW, wire. Live does not ask that the rings are settled.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheNineBitsOfARingAndWhichOfThemTellThatItIsSettled
import Theorems.Thm_APFSEO_On_a_ring_crossed_only_when_settled_five_of_its_nine_bits_are_needed_and_enough_to_tell_that_it_is_settled_and_once_it_may_be_crossed_early_all_nine_are_needed

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper1.Continuation APFOne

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

open ReentryStudy OwnMotion ServedStudy

open APFPaper5.K1.SideAndRing (knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- Liveness of the service and its two drawings. No settlement is demanded here. -/
def Active (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room) :=
  Seeker.Persistence307.paid C hr x w s ∧ lit s.2 = true

def appendW (l : List Lead) : Local :=
  l.foldr (fun f u => (wireAt (gate f)).append u) (.nil gTwo)

def actW (s : Room) (l : List Lead) := l.foldl (fun y f => runAt (gate f) y) s

def wire (i : Fin 2) (b : Bool) : Lead := if b then feedbackAt i else refreshAt i

end CompletionStudy

/-
name: APFSEO_RunsWithABoundOnTheLeadAndFourThatLeadToOneCommonState
title: Runs with a bound on the lead and four that lead to one common state
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: (an instance), bounded, (an instance), block, closedCount, (an instance), from0, from1, from2, from3, exit4. And one that leaves it with a lead of four.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_HowFarOneRingMayBeAheadOfTheOther
import Theorems.Thm_APFSEO_If_neither_of_two_rings_may_be_more_than_one_gate_change_ahead_of_the_other_then_the_changes_come_in_pairs_one_on_each_ring

set_option autoImplicit false

namespace SharedOrigin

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

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

open SerialContact (Click fire run valid advance moves misses path countA countB jointRest)

open ContactStudy (rings)

open SerialContact (hub cycle32 we33)

instance (w : ℕ) (l : List Click) : Decidable (closeBy w l) := by
  unfold closeBy; infer_instance

def bounded (w : ℕ) (l : List Click) :=
  ∀ i : Fin (l.length + 1), closeBy w (l.take i.val)

instance (w : ℕ) (l : List Click) : Decidable (bounded w l) := by
  unfold bounded; infer_instance

def block (u v : Rings) (w : ℕ) (l : List Click) :=
  valid u l = true ∧ misses l = 0 ∧ lead w l ∧ run u l = v

def closedCount (l : List Click) := countA l = countB l

instance (l : List Click) : Decidable (closedCount l) := by
  unfold closedCount; infer_instance

def from0 : List Click :=
  [(0,0,false),(0,2,false),(1,0,false),(0,3,false),(1,2,false),
   (0,0,false),(1,3,false),(0,1,false),(1,0,false),(0,5,false),
   (1,1,false),(0,6,false),(1,5,false),(0,7,false),(1,6,false),
   (1,7,false)]

def from1 : List Click :=
  [(0,0,false),(0,1,false),(1,0,false),(0,6,false),(1,1,false),
   (0,7,false),(1,6,false),(1,7,false)]

def from2 : List Click :=
  []

def from3 : List Click :=
  [(0,4,false),(0,5,false),(1,4,false),(0,7,false),(1,5,false),
   (0,6,false),(1,7,false),(0,0,false),(1,6,false),(0,2,false),
   (1,0,false),(0,3,false),(1,2,false),(0,0,false),(1,3,false),
   (0,1,false),(1,0,false),(0,5,false),(1,1,false),(0,6,false),
   (1,5,false),(0,7,false),(1,6,false),(1,7,false)]

def exit4 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,4,false),(1,4,false),(0,5,false),
   (1,3,false),(0,7,false),(1,2,false),(0,1,false),(1,1,false),(0,6,false)]

end SharedOrigin

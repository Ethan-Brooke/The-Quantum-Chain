/-
name: APFSEO_ATrialOfTheContactAfterSomeRoundsOnEachRingAndTheQuestionAtCellSeventeen
title: A trial of the contact after some rounds on each ring and the question at cell seventeen
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: times, pre, tailA, tailB, post, trial, lastRoom, prediction, test17, sees17, receipt. With two orders to finish by.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoRingsOfARoomAndTheContactPutToThem
import Theorems.Thm_APFSEO_That_contact_is_one_free_wire_on_the_live_service_and_does_to_the_two_rings_just_what_it_says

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

open Blank362 (checkEnd realize)

/-- The alignment can be prepared by up to three complete turns per side. -/
def times (n : ℕ) : List Bool := (List.replicate n (launchAt 4)).flatten

def pre (i j : ℕ) := (launchAt i).map (wire 0) ++ (launchAt j).map (wire 1)

def tailA := List.replicate 5 false

def tailB (b : Bool) := (Blank362.schedule b).map mask

def post (b : Bool) := tailA.map (wire 0) ++ tailB b

def trial (i j : ℕ) (b : Bool) (w : Local) :=
  ((w.append (appendW (pre i j))).append (wireAt contact)).append (appendW (post b))

def lastRoom (i j : ℕ) (b : Bool) (s : Room) := actW (put (actW s (pre i j))) (post b)

def prediction (i j : ℕ) (b : Bool) (u : Rings) : Rings :=
  let y := route (pulse i u.1,pulse j u.2)
  (CompletionStudy.trace y.1 tailA,checkEnd b y.2)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

/-- Gate 7 of bank 1 has interior address 9+1+7 = 17. -/
def test17 : Local := cellTest90 17

def sees17 (C : NNReal) (x : Room) (v : Local) : Prop :=
  InClass C gTwo x ⟨gTwo,v.append test17⟩

def receipt (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room)
    (i j : ℕ) (b : Bool) (v : Rings) : Prop :=
  let word := trial i j b w
  paid C hr x word (lastRoom i j b s) ∧ rings (lastRoom i j b s) = v ∧
  (sees17 C x word ↔ v.2.2 7 = true) ∧
  charge (word.append test17) = keys ∧ ∀ ε, bill86 ε (word.append test17) = 3*ε

end ContactStudy

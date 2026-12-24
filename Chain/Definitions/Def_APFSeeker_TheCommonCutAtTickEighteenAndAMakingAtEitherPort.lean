/-
name: APFSeeker_TheCommonCutAtTickEighteenAndAMakingAtEitherPort
title: The common cut at tick eighteen and a making at either port
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: stem, prior, atGate, slot, key, spent, make, read, collect, marked. Followed by a reading of it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheDetectorReadBeforeTheCrossing
import Definitions.Def_APFSeeker_TwoPortsAtTickEighteenAndWhatIsBrightThere
import Theorems.Thm_APFSEO_The_detector_can_be_read_before_the_ring_is_crossed_again_and_the_bill_and_all_that_may_follow_are_the_same_with_both_orders_still_open
import Theorems.Thm_APFSeeker_On_the_two_nominated_tables_of_links_the_field_at_tick_eighteen_is_one_of_two_bright_pairs_at_one_of_two_ports_and_nothing_at_the_other

set_option autoImplicit false

namespace Ports364

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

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

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

open APFPaper6 APFPaper6.TurnRule3 APFOne.Quarter

open APFOne.TubeForm (tubeFormLinks)

open APFSib.Undoing (nudgedTube)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served reached flight)

open Seeker.Link226 (near echo table arrive finish)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open Blank362 (screen interruption early)

open Seeker.Families090 (cellTestKeys90)

open Seeker.TrialField140 (noFirst liftRun)

open Seeker.Trial142 (flightRun flightCharge carried)

open EchoTiming (launch cut)

/-- One common timing cut. The drive crosses once, the gates update once,
    and the field travels for eighteen first-way ticks while the gates wait. -/
def stem (k : Fin 2) : Local :=
  ((wholeWord k).append (appendW early)).append (flight 18)

noncomputable def prior (a : Bool) (k : Fin 2) : StQ gTwo :=
  ((liftRoom (table a) (served k)).1,(actW (served k) early).2)

noncomputable def atGate (a : Bool) (k : Fin 2) : StQ gTwo :=
  ((((served k).1.1, Seeker.Native142.state 18 (table a)),
    (reached 18 (liftRoom (table a) (served k))).1.2), (actW (served k) early).2)

def slot (d : Bool) := TiedGrid.wayRec true (0,0) (port d) true

def key (d : Bool) : Rec gTwo := Sum.inl (slot d)

noncomputable def spent (d : Bool) := insert (key d) keys

def make (d : Bool) : Fr gTwo gTwo := .grid _ (.mk _ true (port d) true)

def read (d : Bool) : Fr gTwo gTwo := .grid _ (.rd _ true (port d) true)

def collect (d : Bool) : Local := .cons (make d) (.single (read d))

noncomputable def marked (a : Bool) (k : Fin 2) := actQO (make a) (atGate a k)

end Ports364

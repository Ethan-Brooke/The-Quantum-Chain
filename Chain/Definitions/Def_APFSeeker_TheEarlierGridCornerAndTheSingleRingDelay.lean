/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_TheEarlierGridCornerAndTheSingleRingDelay
title: A raw comparison at one actual incoming corner and the word of repeated first-ring knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: A raw comparison at one actual incoming corner and the word of repeated first-ring knocks. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSamplesAndAChoiceMadeByTheMarks

set_option autoImplicit false

namespace Seeker.Timing247

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

/-- The all-lower second-way corner, prior to the three focusing ticks. -/
def corner (s : Room) : Joint2 := s.1.2 site ⟨-1,-1,-1⟩

/-- On the two earlier sources the compared entries are unit real signs.
This function on raw inputs makes no claim of native observability. -/
def relative (s : Room) : Bool := (corner s).1.r == (corner s).2.r

def waitFor : ℕ → W
  | 0 => .nil _
  | n+1 => (waitFor n).append (nativeWord 0)

def pause (n : ℕ) := onset.append (waitFor n)
def delayed (n : ℕ) := (pause n).append twiceHere
noncomputable def cycleWord (n : ℕ) := (delayed n).append closeWord

end Seeker.Timing247

/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_TwoOutputsOfOneRingAndTwoRingsOfOneRoom
title: One mark read on its two sides and a list of knocks interpreted on both rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: One mark read on its two sides and a list of knocks interpreted on both rings. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_task_and_whole_bill_at_every_calibrated_knock_history
import Definitions.Def_APFSib_K2OnTalliesSsRawFormReadAsTalliesARingsTwoSidesAsOneGaussianNumberMovesAndRunsOnSTheSameRatioAndAControlReadingOfFivesInTheFirstSize
import Definitions.Def_APFSib_AFormReadInStepsPlacesEachReadingOnePlaceCrossedOrNotAsItWasTheReEnteringMarkOnItsTwoSidesAndItsSidesAsOnePlace

set_option autoImplicit false

namespace Seeker.Side251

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

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
/-- Inside a ring, the numbered sides are the two actual outputs, in the installed order. -/
def sides (d : D) : Fin 2 → Bool := fun j => if j = 0 then d.1 else d.2

/-- Outside a ring the index names a ring, never an output. -/
def reading (s : Room) (k : Fin 2) : D := readD (context89 s.2 k)

def rawPair (s : Room) (k : Fin 2) : ℤ × ℤ := output (reading s k)

/-- The physical list is chronological. The K2 action evaluates the tail first. -/
def stripWord : List Move → List (RMove 2)
  | [] => []
  | none :: xs => stripWord xs ++ [.knock 0, .knock 1]
  | some k :: xs => stripWord xs ++ [.knock k]

def mirror (d : D) : D := (d.1,!d.2)

def linked (s : Room) : Prop := reading s 1 = reading s 0

def keepOne (F : D → D) : Prop := ∀ d, (F d).1 = d.1

def respectsTurn (F : D → D) : Prop := ∀ d, F (J d) = J (F d)

end Seeker.Side251

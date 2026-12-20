/-
APF Foundation Ledger — private research, Seeker 252
name: APFSeeker_TheEarlierRingInTheFirstContactAndTheLocalFieldSign
title: Raw predecessor on one modulator and two local readings before the writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 Injective106, Contact249, Ancestry250 and Side251.
statement: Raw predecessor on one modulator and two local readings before the writer. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_knock_of_the_original_wire_is_one_round_of_the_two_sides

set_option autoImplicit false

namespace Seeker.Reference252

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
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)

abbrev Ring := APFMark.Inside.St modulator

/-- The old arguments occur as subterms of the redrawn NOR gates.
These projections are mathematical functions on syntax. -/
def leftBranch : Form → Form
  | .cross (.beside u _) => u
  | _ => .blank

def rightBranch : Form → Form
  | .cross (.beside _ v) => v
  | _ => .blank

def insideCross : Form → Form
  | .cross u => u
  | _ => .blank

def backStep (x : Ring) : Ring :=
  (x.1,fun j => match j.val with
    | 0 => x.2 0
    | 1 => leftBranch (x.2 2)
    | 2 => leftBranch (x.2 7)
    | 3 => rightBranch (x.2 2)
    | 4 => rightBranch (x.2 3)
    | 5 => rightBranch (x.2 4)
    | 6 => rightBranch (x.2 8)
    | 7 => rightBranch (x.2 5)
    | _ => rightBranch (x.2 1))

def backFeed (x : Ring) : Ring :=
  (x.1,fun j => if j = 0 then insideCross (x.2 0) else x.2 j)

def beforeKnock (x : Ring) : Ring := backFeed (backStep^[4] x)
def partnerOf (x : Ring) : Ring := (fun _ => .cross (x.1 0),(beforeKnock x).2)
def current (x : Ring) : D := readD (readsCell x)
def unturned (x : Ring) : D := current (beforeKnock x)
def saved (x : Ring) : Bool := value (x.1 0)
def localRing (s : Room) : Ring := firstOf (startRow s).2

/-- One Boolean projection of the other field component at the same site. -/
def nextBit (s : Room) : Bool := decide ((s.1.2 site bottom).2.r < 0)

def signedBy (x : Ring) (b : Bool) : Bool := (current x).1 == b
def fitted (x : Ring) (b : Bool) : Joint2 :=
  packetAt (output (if signedBy x b then rev (current x) else current x)) (signedBy x b)

def inferredTable (x : Ring) : Joint2 :=
  pairRead (aim (current x) (saved x)) (current x)

def three : W := (nativeWord 0).append twiceHere
def afterThree (s : Room) := after 0 (after 0 (after 0 s))
def returnWord : W := lower.append three
def returned (s : Room) := afterThree (startRow s)

end Seeker.Reference252

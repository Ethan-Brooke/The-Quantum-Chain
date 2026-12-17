/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_AListOfSharedAndIndividualKnocksFromOneCopy
title: A native history of shared and separate knocks with three ordinary step counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: A native history of shared and separate knocks with three ordinary step counts. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoCalibratedStartsAndAnOriginalHistoryIntoEither

set_option autoImplicit false

namespace Seeker.Ancestry250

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
/-- The list is in execution order. None denotes one genuine coupled knock.
A named ring takes a marks-only step. -/
abbrev Move := Option (Fin 2)

def word : List Move → W
  | [] => .nil _
  | .none :: xs => coupled.append (word xs)
  | .some k :: xs => (nativeWord k).append (word xs)

def along (n : ℕ) (d : D) := (J^[n]) d

def frameGain (d : D) (i : Bool) := output (if i then rev (J d) else J d)
def fieldFor (d : D) (i : Bool) := inlet (packetAt (frameGain d i) i)

def position (xs : List Move) (d : D) := along (xs.count none) d

def chart (i : Bool) (d : D) (first second : ℕ) (s : Room) : Prop :=
  stable s ∧ (∀ k, s.1.1 k = false) ∧ s.1.2 = fieldFor d i ∧
  (view s).1 = along first d ∧ (view s).2.1 = along second d

def nextBoth (s : Room) : Room := act (.knockBoth (0,0)) s

def inStep (t : Room) : Prop := high t ∧ high (nextBoth t)

end Seeker.Ancestry250

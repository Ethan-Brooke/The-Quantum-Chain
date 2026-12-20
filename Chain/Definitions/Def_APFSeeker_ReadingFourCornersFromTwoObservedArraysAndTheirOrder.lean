/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_ReadingFourCornersFromTwoObservedArraysAndTheirOrder
title: The readout takes raw entries at the two actual cuts and uses neither an input label nor a complex multiplication operation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: The readout takes raw entries at the two actual cuts and uses neither an input label nor a complex multiplication operation. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_BeforeAndAfterTheSameTwoChecksAtAFixedCut

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

/-- Use just sign coincidences from the first array to recover each ring's
internal sign. The cross terms use the first row change between two arrays. -/
def unpack (X Y : JointM) : APFTwoG.TwoWays.Joint2 :=
  let r := changeAt X Y
  (⟨0, -2 * X 0 0 * X 1 0, -r.re, -r.im⟩,
   ⟨r.re, r.im, 0, 2 * X 0 0 * X 0 1⟩)

def gaussian (x : D) : GaussianInt := ⟨signZ x.1,signZ x.2⟩

def sheet (x y : D) : JointM :=
  pairM (gaussian (RingTest.rev x)) (gaussian y)

def exposed (s : Room) : Prop :=
  let A := joint s.2
  let B := twice A
  let third := knockSecond B
  let V := twice third
  let y := finish A B s
  let t := nextCut A B s
  let v := lastCut A B third V s
  Executes step (readPair A B) s y ∧ stable y ∧ joint y.2 = B ∧
  Executes step (nativeWord 1) y t ∧ stable t ∧ joint t.2 = third ∧
  Executes step (readPair third V) t v ∧ stable v ∧ joint v.2 = V ∧
  Executes step (offerAll A) s v ∧ v.1 = s.1 ∧
  ∀ X Y L M, (∃ out, Executes step (series X Y L M) s out) ↔
    X = A ∧ Y = B ∧ L = third ∧ M = V

def endCheck (s : Room) : Room :=
  let A := joint s.2
  let B := twice A
  let third := knockSecond B
  lastCut A B third (twice third) s

end Seeker.Read246

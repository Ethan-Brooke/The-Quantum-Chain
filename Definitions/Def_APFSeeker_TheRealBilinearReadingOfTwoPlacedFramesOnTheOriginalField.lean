/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_TheRealBilinearReadingOfTwoPlacedFramesOnTheOriginalField
title: The real part of the ordered bilinear amplitude on two placed frames and a common-multiplier test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The real part of the ordered bilinear amplitude on two placed frames and a common-multiplier test. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheExtremalPairAndTheFiveWorldTurns

set_option autoImplicit false

namespace Seeker.Persistence270

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open APFSib.WorldTurned

def evalRow (j f : Num4) :=
  (j.r*f.r-j.x*f.x+j.y*f.y-j.z*f.z,
   j.r*f.x+j.x*f.r+j.y*f.z+j.z*f.y)

def evalPair (j : Joint2) (f g : Num4) :=
  let a := evalRow j.1 g
  let b := evalRow j.2 g
  f.r*a.1 - f.x*a.2 + f.y*b.1 - f.z*b.2

def amp (F : JField) (c d : Pos3 × Num4) :=
  evalPair (F (atPlace c.1) (atPlace d.1)) c.2 d.2

def factor (F : JField) (T : Pos3 × Num4 → Pos3 × Num4) (k : ℤ) :=
  ∀ c d, amp F (T c) (T d) = k * amp F c d

def five (F : JField) (k : ℤ) : Prop :=
  ¬ factor F turnX k ∧ ¬ factor F turnY k ∧ ¬ factor F turnZ k ∧
  ¬ factor F turnQuarter k ∧ ¬ factor F turnThird k

def tied (a b : ℤ) : Joint2 := (⟨0,0,a,b⟩,⟨-a,-b,0,0⟩)

def passes (F : JField) : Prop :=
  factor F turnX 1 ∧ factor F turnY 1 ∧ factor F turnZ 1 ∧
  factor F turnQuarter 2 ∧ factor F turnThird 4

end Seeker.Persistence270

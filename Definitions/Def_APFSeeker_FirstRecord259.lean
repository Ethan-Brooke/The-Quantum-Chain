/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_FirstRecord259
title: Actual reset and writing boundaries of the two original timing histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: Actual reset and writing boundaries of the two original timing histories. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_recognizing_agreement_requires_a_grid_record_and_distinct_offers

set_option autoImplicit false

namespace Seeker.Write259

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)

noncomputable def toReset (m : Memory) (i : Bool) : W :=
  ((lead m i).append remaining).append reset

noncomputable def cleared (m : Memory) (i : Bool) : Room :=
  ((atTime i (src m)).1,named83)

noncomputable def focused (m : Memory) (i : Bool) : Room :=
  FieldLap130.afterLap false (cleared m i)

noncomputable def record (m : Memory) (i : Bool) : Room := written (focused m i)

def make : W := .single (TurnWriter.writer site)

noncomputable def toRecord (m : Memory) (i : Bool) : W :=
  (((toReset m i).append (FieldLap130.lap false)).append Coupling.motion).append make

noncomputable def keep : W := (pKeepTwo site).val.2

def key : TiedGrid.Rc := TiedGrid.pairRec (0,0) site false

/-- The incoming first reading after the prescribed knock, expressed in integer coordinates. -/
def heading (m : Memory) : ℤ × ℤ := output (headRead (entrance m true))

def multiplier (m : Memory) (i : Bool) : ℤ × ℤ :=
  let h := heading m
  if i then (-8*h.1,-8*h.2) else (8*h.1,8*h.2)

end Seeker.Write259

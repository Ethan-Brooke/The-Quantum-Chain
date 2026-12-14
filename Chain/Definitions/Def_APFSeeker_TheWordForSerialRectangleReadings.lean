/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_TheWordForSerialRectangleReadings
title: Word in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Word160.lean and its original source and build records.
statement: Definitions for word on the stated source domain.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.Word160

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open Seeker.Trial142 (context tick uniqueEnd)

/-- Near repeats inside a strip. Across also crosses into its neighboring strip. -/
inductive Route where | near | across
  deriving DecidableEq

def pickup : Route → V3
  | .near => ⟨2,-1,-3⟩
  | .across => ⟨4,-3,-5⟩

def detector : Route → V3
  | .near => ⟨2,-3,-2⟩
  | .across => ⟨4,-5,-4⟩

def pickupKey (r : Route) := TiedGrid.wayRec true (context 14).1 (pickup r) false

def detectorKey (r : Route) := TiedGrid.wayRec true (context 19).1 (detector r) false

def pick (r : Route) : Fr (context 14) (context 14) := .grid _ (.mk _ true (pickup r) false)

def make (r : Route) : Fr (context 19) (context 19) := .grid _ (.mk _ true (detector r) false)

def read (r : Route) : Fr (context 19) (context 19) := .grid _ (.rd _ true (detector r) false)

def recordFirst : Word Fr (context 13) (context 13) :=
  .cons Receiver148.make (.single Receiver148.read)

def first (k : Fin 2) := ((Knock132.wholeWord k).append Receiver148.toCut).append recordFirst

def written (z : StQ gTwo) := actQO Receiver148.make (Receiver148.cut z)

def laps : Route → Word Fr (context 14) (context 14)
  | .near => .nil _
  | .across => .cons (tick 14) (.cons (tick 15) (.cons (tick 16)
      (.cons (tick 17) (.cons (tick 18) (.single (tick 19))))))

def afterLaps : Route → StQ (context 14) → StQ (context 14)
  | .near, t => t
  | .across, t => actQO (tick 19) (actQO (tick 18) (actQO (tick 17)
      (actQO (tick 16) (actQO (tick 15) (actQO (tick 14) t)))))

def transfer (r : Route) : Word Fr (context 13) (context 14) := .cons (tick 13) (laps r)

def arrived (r : Route) (t : StQ (context 13)) := afterLaps r (actQO (tick 13) t)

def toPickup (r : Route) (k : Fin 2) := (first k).append (transfer r)

def leg : Word Fr (context 14) (context 19) := .cons (tick 14) (.cons (tick 15)
    (.cons (tick 16) (.cons (tick 17) (.single (tick 18)))))

def atSecond (r : Route) (t : StQ (context 14)) := actQO (tick 18) (actQO (tick 17)
    (actQO (tick 16) (actQO (tick 15) (actQO (tick 14) (actQO (pick r) t)))))

def scan (r : Route) : Word Fr (context 14) (context 19) := .cons (pick r) leg

def toSecond (r : Route) (k : Fin 2) := (toPickup r k).append (scan r)

def closing (r : Route) : Word Fr (context 19) gTwo := .cons (make r)
    (.cons (read r) (.cons Receiver148.read (.cons (tick 19) (.single (tick 20)))))

def terminal (r : Route) (s : StQ (context 19)) := actQO (tick 20) (actQO (tick 19) (actQO (make r) s))

def full (r : Route) (k : Fin 2) := (toSecond r k).append (closing r)

end Seeker.Word160

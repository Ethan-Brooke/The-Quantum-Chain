/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_TheReceiverForPerpendicularStripReading
title: Receiver in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, Receiver148.lean and its original source and build records.
statement: The original clock runs X,Y,Z,X,Y after the filtered eighth tick.
-/
import Theorems.Thm_APFSeeker_the_planar_trial_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Receiver148

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open Trial142 (context tick flight reached uniqueEnd)

open APFOne.TicksBeforePair (site)

def pickup : V3 := ⟨2,1,-3⟩

def detector : V3 := ⟨2,-1,-2⟩

def pickupKey := TiedGrid.wayRec true (context 8).1 pickup false

def detectorKey := TiedGrid.wayRec true (context 13).1 detector false

def pickupAddr : Rec gTwo := Sum.inl pickupKey

def detectorAddr : Rec gTwo := Sum.inl detectorKey

noncomputable def paid := insert detectorAddr (insert pickupAddr Dispatch.keys)

def pick : Fr (context 8) (context 8) := .grid _ (.mk _ true pickup false)

def make : Fr (context 13) (context 13) := .grid _ (.mk _ true detector false)

def read : Fr (context 13) (context 13) := .grid _ (.rd _ true detector false)

/-- The original clock runs X,Y,Z,X,Y after the filtered eighth tick. -/
def leg : Word Fr (context 8) (context 13) :=
  .cons (tick 8) (.cons (tick 9) (.cons (tick 10) (.cons (tick 11) (.single (tick 12)))))

def propagate (s : StQ (context 8)) : StQ (context 13) :=
  actQO (tick 12) (actQO (tick 11) (actQO (tick 10) (actQO (tick 9) (actQO (tick 8) s))))

def toCut : Word Fr gTwo (context 13) := (flight 8).append (.cons pick leg)

def close : Word Fr (context 13) gTwo :=
  .cons make (.cons read (.cons (tick 13) (.single (tick 14))))

def scan := toCut.append close

def full (k : Fin 2) := (Knock132.wholeWord k).append scan

def cut (s : StQ gTwo) := propagate (actQO pick (reached 8 s))

def last (s : StQ (context 13)) : StQ gTwo :=
  actQO (tick 14) (actQO (tick 13) (actQO make s))

def finish (s : StQ gTwo) := last (cut s)

end Seeker.Receiver148

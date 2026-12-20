/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_OneTubeAndTwoReadingsOfTheFirstTick
title: Two selections at one reached tick and one detector on the same tube
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Two selections at one reached tick and one detector on the same tube. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_detector_history_is_one_executed_extension_of_the_original_writer

set_option autoImplicit false

namespace Seeker.Tube226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)
open Seeker.Trial142 (clock tick)
open APFPaper6.TwoWays (Joint2 firstOpen gainFirst)
open Seeker.Native142 (slice)

def loc (a : Bool) : V3 := ⟨0,if a then 1 else -1,0⟩
def focus : V3 := ⟨0,0,-2⟩
def pickup : V3 := ⟨0,-1,-2⟩
def entry (p : V3) (a : Bool) := TiedGrid.wayRec true (1,0) p a
def key (p : V3) (a : Bool) : Rec gTwo := Sum.inl (entry p a)
def make (p : V3) (a : Bool) : Fr (context 1) (context 1) := .grid _ (.mk _ true p a)
def read (p : V3) (a : Bool) : Fr (context 1) (context 1) := .grid _ (.rd _ true p a)
def get (p : V3) (a : Bool) : Word Fr (context 1) (context 1) :=
  .cons (make p a) (.single (read p a))

def fly (m : Nat) : (n : Nat) → Word Fr (context m) (context (m+n))
  | 0 => .nil _
  | n+1 => (fly m n).append (.single (tick (m+n)))

def out (m : Nat) (x : StQ (context m)) : (n : Nat) → StQ (context (m+n))
  | 0 => x
  | n+1 => actQO (tick (m+n)) (out m x n)

def flow (m : Nat) (v : V3 → Joint2) : Nat → V3 → Joint2
  | 0 => v
  | n+1 => Native142.next tubeFormLinks (clock (m+n)+1) (flow m v n)

def chosen (a : Bool) (p : V3) : Joint2 :=
  if p = loc a then gainFirst a (Native142.value tubeFormLinks 1 (loc a)) else zeroJ

def splitAt (k : Fin 2) := (Knock132.wholeWord k).append (flight 1)
noncomputable def here (k : Fin 2) := reached 1 (liftRoom tubeFormLinks (served k))
def branch (k : Fin 2) (a : Bool) := (splitAt k).append (get (loc a) a)
noncomputable def arm (k : Fin 2) (a : Bool) := actQO (make (loc a) a) (here k)
def route (k : Fin 2) (a : Bool) : Word Fr gTwo gTwo := (branch k a).append (fly 1 5)
noncomputable def meet (k : Fin 2) (a : Bool) : StQ gTwo := out 1 (arm k a) 5

def probe : Word Fr gTwo gTwo :=
  ((flight 1).append (get pickup false)).append (fly 1 2)
def done (x : StQ gTwo) : StQ gTwo := out 1 (actQO (make pickup false) (reached 1 x)) 2
noncomputable def four (a : Bool) := insert (key (loc a) a) keys
noncomputable def five (a : Bool) := insert (key pickup false) (four a)

end Seeker.Tube226

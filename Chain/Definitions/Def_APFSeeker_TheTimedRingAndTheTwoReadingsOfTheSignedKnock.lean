/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_TheTimedRingAndTheTwoReadingsOfTheSignedKnock
title: One registered flight, the gate-seven offer, and the site map with its sign read from the ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: One registered flight, the gate-seven offer, and the site map with its sign read from the ring. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_reproduces_the_first_coupled_direction_and_no_paid_pair_of_words_can_keep_it
import Theorems.Thm_APFSib_the_knock_step_is_the_knock_after_the_third_axis_map_a_hold_that_couples_the_mirror_node_and_the_only_whole_number_step_that_moves

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

def startAt (a : ℕ) := reached 0 a home

def prepare (a : ℕ) := serveThenSettle89.append (knocks 0 a)

def unitWord := flightWord91.append (Knock132.nativeWord 0)

def path (a : ℕ) : ℕ → Word Fr gTwo gTwo
  | 0 => prepare a
  | n+1 => (path a n).append unitWord

def room (a n : ℕ) : Room := Seeker.Orbit101.room101 n (reached 0 n (startAt a))

def gateSeven (s : Room) := LawsOfForm.value (s.2.2 8)
def offer (b : Bool) := Tap150.calibrated 8 b (home.2.1 0)

def polar (b : Bool) : ℂ := if b then -1 else 1
def rowPolar (u : Bool) (b : Bool) := if u then polar b else -polar b

def signedValue (u b : Bool) (z : C2) : C2 :=
  (rowPolar u b * conj z.1, -rowPolar u b * conj z.2)

def readKnock (u b : Bool) (z : C2) : C2 :=
  (I * (signedValue u b z).2, I * (signedValue u b z).1)

def siteKnock (p : V3) (z : Num4) : Num4 :=
  RoundWalk.scaleN (coef 1 p) (APFSib.Links.iTurn (RoundWalk.sigX z))

def placedKnock (mask : V3 → Bool) (F : JField) : JField := fun p q =>
  if mask q then (siteKnock q (F p q).1,siteKnock q (F p q).2) else F p q

end

end Seeker.Mark216

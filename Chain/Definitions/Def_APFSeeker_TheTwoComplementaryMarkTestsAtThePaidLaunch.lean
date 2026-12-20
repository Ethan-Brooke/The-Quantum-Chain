/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_TheTwoComplementaryMarkTestsAtThePaidLaunch
title: A common preparation, the native ring knock and two complementary positive tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: A common preparation, the native ring knock and two complementary positive tests. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_reference_is_present_at_a_reached_fourth_tick_and_the_two_hits_are_mutually_exclusive
import Theorems.Thm_APFSeeker_the_restored_ring_selects_the_sign_seen_by_the_wire

set_option autoImplicit false

namespace Seeker.Switch226

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFMark.Inside (Wire runWire twoModulators)
open Seeker.Knock132 (after afterMem nativeWord)
open Seeker.Homes223 (base setup ready full)
open Seeker.Held094 (memory94)
open Seeker.Dispatch (keys Room)
open Seeker.Domain089 (context89)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Relative225 (prepare source get seven put move)

def selected (k : Fin 2) : Bool := decide (k = 0)
def sense (d : Bool) : Wire twoModulators.dims :=
  (fun _ => if d then .var 6 else .cross (.var 6),fun k => .var (2+k.val))
def observe (s : Room) (d : Bool) : Room :=
  (s.1,runWire twoModulators.dims (sense d) s.2)
def gate (d : Bool) : Word Fr gTwo gTwo :=
  .cons (.marks (0,0) (.wire twoModulators (sense d)))
    (.single (.marks (0,0) (.read twoModulators 0)))
def primed (k : Fin 2) := (prepare.append setup).append (nativeWord k)
noncomputable def placed (k : Fin 2) := after k (ready (source named83))
def drive (a : Bool) := (get site a).append Split146.flight
def endOf (s : Room) (a : Bool) := move (put site a s)
def gated (k : Fin 2) (d a : Bool) := ((primed k).append (gate d)).append (drive a)

end Seeker.Switch226

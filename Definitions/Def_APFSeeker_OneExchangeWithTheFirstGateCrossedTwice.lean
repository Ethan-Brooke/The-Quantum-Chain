/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_OneExchangeWithTheFirstGateCrossedTwice
title: An exchange with two additional crossings in one expression
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: Gate zero receives the very same form as in the original exchange with two crossings around it. All other assignments are unchanged.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_at_the_two_original_settled_cuts_a_held_difference_is_equivalent_to_one_admitted_return

set_option autoImplicit false

namespace Seeker.Return304
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

variable {C : NNReal} {n : Fin 4}

def wrapped : Wire twoModulators.dims :=
  (exchangeFour.1, fun i =>
    if i.val = 1 then .cross (.cross (exchangeFour.2 i)) else exchangeFour.2 i)

def turn (x : Room) : Room := push wrapped x

def visits : Nat → LocalWord
  | 0 => .nil _
  | k+1 => (visits k).append (instruction wrapped)

end Seeker.Return304

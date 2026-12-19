/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_OneFixedRecoveryWordForEitherDrive
title: A fixed recovery schedule for both drives
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: Commands operate on the first ring. The input stays put. An ordinary update and a turn of the two signs are the only two fragments.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_single_decoder_lasts_exactly_while_the_reachable_physical_profiles_stay_apart
import Definitions.Def_APFPaper5_K2_HoldWord

set_option autoImplicit false

namespace Seeker.Recovery302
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

variable {C : NNReal} {n : Fin 4}

def contact : Bool → Fr gTwo gTwo
  | false => tick 0
  | true => turn

def word : List Bool → LocalWord
  | [] => .nil _
  | c :: cs => (Word.single (contact c)).append (word cs)

def stateAt (s : Room) (cs : List Bool) : Room :=
  cs.foldl (fun x c => act (contact c) x) s

def evolve (a : Bool) (g : Gates) (c : Bool) : Gates :=
  if c then op 2 g else eightStep a g

def course (a : Bool) (g : Gates) (cs : List Bool) := cs.foldl (evolve a) g

def opening : List Bool := List.replicate 5 false

def remaining : List Bool :=
  [true,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,false,false]

def recover := opening ++ remaining

def target (a : Bool) : Fin 4 := if a then 3 else 2

def erase301 : Script := clearSigns ++ [1,2,0,0,0,2]

def rawSide (s : Room) : Bool := (context89 s.2 0).2 3

end Seeker.Recovery302

/-
APF Foundation Ledger — private research, Seeker 301
name: APFSeeker_TheInternalExchangeAndReturnToTheHeldSigns
title: An internal exchange and ordinary re-entry at the original first ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 300.
statement: The Boolean command selects a fixed wire or a ring update. The word is independent of the sampled value.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_three_address_trial_distinguishes_recovery_from_a_kept_record

set_option autoImplicit false

namespace Seeker.Latch301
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

variable {C : NNReal} {n : Fin 4}

/-- Interchange only the first feedback input and gate 1. Both listed marks stay put. -/
def interior : Wire twoModulators.dims :=
  (fun i => .var i.val,
   fun j => .var (if j.val = 0 then 4 else if j.val = 2 then 2 else 2 + j.val))

def pulse : Bool → Fr gTwo gTwo
  | true => .marks (0,0) (.wire twoModulators interior)
  | false => tick 0

def sequenceWord : List Bool → LocalWord
  | [] => .nil _
  | c :: u => (Word.single (pulse c)).append (sequenceWord u)

def progress (s : Room) (cs : List Bool) : Room :=
  cs.foldl (fun x c => act (pulse c) x) s

abbrev Reading := Bool × (Fin 8 → Bool)

def transition (x : Reading) : Bool → Reading
  | true => (x.2 1, fun j => if j = 1 then x.1 else x.2 j)
  | false => (x.1,eightStep x.1 x.2)

def trajectory (x : Reading) (cs : List Bool) : Reading := cs.foldl transition x

def quiet (m : Nat) := List.replicate m false

def transfer (k : Nat) := [true] ++ quiet k ++ [true]

def storeBit (k m : Nat) := (transfer k ++ quiet 5) ++ quiet m

def cutAt (v : Bool) := returning (if v then 3 else 4)

def pole (v : Bool) : Fin 4 := if v then 0 else 2

def fieldAt (p : Fin 4) : Reading := (input p,eight p)

noncomputable def stopped (n : Fin 4) (v : Bool) (k m : Nat) :=
  progress (room n (cutAt v)) (storeBit k m)

def historyTo (n : Fin 4) (v : Bool) (k m : Nat) : LocalWord :=
  (prefixAt n (cutAt v)).append (sequenceWord (storeBit k m))

noncomputable def readingWord (n : Fin 4) (j : Fin 8) (v : Bool) : LocalWord :=
  Tap150.calibrated (Timed150.j 0 j) v ((reached 0 n.val home).2.1 0)

def repetitions (w : LocalWord) : Nat → LocalWord
  | 0 => .nil _
  | m+1 => (repetitions w m).append w

def clearSigns : Script := [2,2,1,0,1]

end Seeker.Latch301

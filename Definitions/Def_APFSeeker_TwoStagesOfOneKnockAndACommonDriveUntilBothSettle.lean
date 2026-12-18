/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_TwoStagesOfOneKnockAndACommonDriveUntilBothSettle
title: Two starts seen under one sign and update sequence
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Two starts seen under one sign and update sequence. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_old_gate_one_answer_can_be_read_and_then_lost_inside_the_very_same_paid_history

set_option autoImplicit false

namespace Seeker.Raw285

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284

abbrev Index := Fin 11 × Fin 9
abbrev Link := ℕ × Index
abbrev Entry := ℕ × ℕ × Link × Link

/-- The first two numbers store the gates in order, gate zero in the low bit.
For either input level, tag 0 gives the successor, 1 identifies the two readings,
and 2 or 3 identifies one of the readings with its own two-knock twin. -/
def rows : Fin 11 → Fin 9 → Entry :=
  ![![(154,148,(0,0,1),(0,0,2)),
      (146,148,(0,0,3),(0,0,4)),
      (130,132,(0,0,5),(0,0,6)),
      (150,148,(1,0,0),(1,0,0)),
      (134,132,(1,0,0),(1,0,0)),
      (190,180,(0,0,7),(2,0,0)),
      (174,164,(0,0,8),(2,0,0)),
      (16,20,(0,1,0),(0,1,1)),
      (16,52,(0,1,2),(0,1,3))],
    ![(215,213,(1,0,0),(1,0,0)),
      (198,196,(1,0,0),(1,0,0)),
      (215,85,(2,0,0),(2,0,0)),
      (198,68,(0,1,4),(0,1,5)),
      (36,101,(0,1,6),(0,1,7)),
      (36,100,(0,1,8),(1,0,0)),
      (117,97,(0,2,0),(0,2,1)),
      (100,96,(0,2,2),(0,2,3)),
      (117,101,(0,2,4),(0,2,5))],
    ![(65,105,(0,2,6),(0,2,7)),
      (64,104,(0,2,8),(0,3,0)),
      (101,111,(0,3,1),(3,0,0)),
      (100,110,(0,3,2),(3,0,0)),
      (65,97,(1,0,0),(1,0,0)),
      (64,96,(1,0,0),(1,0,0)),
      (105,73,(1,0,0),(1,0,0)),
      (104,72,(1,0,0),(1,0,0)),
      (111,75,(0,3,3),(2,0,0))],
    ![(110,74,(0,3,4),(2,0,0)),
      (97,1,(0,3,5),(0,3,6)),
      (101,1,(0,3,7),(0,3,8)),
      (1,9,(0,4,0),(0,4,1)),
      (1,11,(0,4,2),(0,4,3)),
      (105,249,(3,0,0),(3,0,0)),
      (104,232,(0,4,4),(0,4,5)),
      (97,249,(3,0,0),(3,0,0)),
      (96,232,(0,4,6),(0,4,7))],
    ![(249,217,(1,0,0),(1,0,0)),
      (232,200,(1,0,0),(1,0,0)),
      (249,153,(2,0,0),(2,0,0)),
      (232,136,(0,4,8),(0,5,0)),
      (75,10,(0,5,1),(0,5,2)),
      (74,10,(0,5,3),(0,5,0)),
      (111,10,(0,5,4),(2,0,0)),
      (110,10,(0,5,4),(2,0,0)),
      (10,154,(0,5,5),(0,5,6))],
    ![(10,138,(0,5,7),(1,0,0)),
      (9,155,(0,5,8),(0,6,0)),
      (8,138,(0,6,1),(0,6,2)),
      (11,155,(0,6,3),(0,6,4)),
      (1,155,(0,6,5),(0,6,6)),
      (155,146,(0,6,7),(0,6,8)),
      (138,130,(0,7,0),(0,7,1)),
      (155,154,(0,7,2),(0,7,3)),
      (217,144,(2,0,0),(2,0,0))],
    ![(200,128,(0,7,4),(0,7,5)),
      (219,154,(2,0,0),(2,0,0)),
      (202,138,(0,4,8),(0,5,0)),
      (153,144,(0,6,7),(0,6,8)),
      (136,128,(0,7,0),(0,7,1)),
      (249,144,(2,0,0),(2,0,0)),
      (232,128,(0,7,4),(0,7,5)),
      (144,150,(0,0,3),(0,0,4)),
      (128,134,(0,0,5),(0,0,6))],
    ![(154,190,(0,7,6),(3,0,0)),
      (138,174,(0,7,7),(3,0,0)),
      (144,146,(1,0,0),(1,0,0)),
      (128,130,(1,0,0),(1,0,0)),
      (10,190,(0,7,8),(3,0,0)),
      (10,174,(0,7,8),(3,0,0)),
      (146,16,(0,8,0),(0,8,1)),
      (154,16,(0,8,2),(0,8,3)),
      (155,16,(0,8,4),(0,8,5))],
    ![(150,215,(3,0,0),(3,0,0)),
      (134,198,(0,8,6),(0,8,7)),
      (146,215,(3,0,0),(3,0,0)),
      (130,198,(0,8,8),(0,9,0)),
      (144,215,(3,0,0),(3,0,0)),
      (128,198,(0,8,8),(0,9,0)),
      (180,36,(0,9,1),(0,9,2)),
      (164,36,(0,9,3),(0,1,5)),
      (190,36,(0,9,4),(2,0,0))],
    ![(174,36,(0,9,4),(2,0,0)),
      (20,117,(0,9,5),(0,9,6)),
      (4,100,(0,9,7),(0,9,8)),
      (52,117,(0,10,0),(0,10,1)),
      (16,117,(0,10,2),(0,10,3)),
      (213,65,(2,0,0),(2,0,0)),
      (196,64,(0,10,4),(0,10,5)),
      (245,101,(2,0,0),(2,0,0)),
      (228,100,(0,1,4),(0,1,5))],
    ![(85,65,(0,2,0),(0,2,1)),
      (68,64,(0,2,2),(0,2,3)),
      (215,65,(2,0,0),(2,0,0)),
      (198,64,(0,10,4),(0,10,5)),
      (36,111,(0,10,6),(3,0,0)),
      (36,110,(0,10,6),(3,0,0)),
      (117,1,(0,10,7),(0,10,8)),
      (65,249,(3,0,0),(3,0,0)),
      (64,232,(0,4,6),(0,4,7))]]

def pick (i : Index) := rows i.1 i.2

def links (b : Bool) (i : Index) : Link :=
  if b then (pick i).2.2.2 else (pick i).2.2.1

def first (b : Bool) (i : Index) : Stage := (b,unpack (pick i).1)

def last (b : Bool) (i : Index) : Stage := (b,unpack (pick i).2.1)

def edgeCheck (b : Bool) (i : Index) (j : Fin 8) : Bool :=
  let x := command false (first b i)
  let y := command false (last b i)
  let e := links b i
  match e.1 with
  | 0 => x.2 j == (first b e.2).2 j && y.2 j == (last b e.2).2 j
  | 1 => x.2 j == y.2 j
  | 2 => x.2 j == x.2 (mate j)
  | _ => y.2 j == y.2 (mate j)

def safe (x y : Stage) : Prop := x ≠ y ∧ x ≠ twin x ∧ y ≠ twin y

def noStop (b : Bool) (i : Index) : Bool :=
  !(atRest (first b i) && atRest (last b i))

end Seeker.Raw285

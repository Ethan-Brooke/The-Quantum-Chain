/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_ThreeStartsForTheWithdrawnSignAndTheirFiniteTransitionCertificate
title: The two adjacent rests, first low response and the identifications that persist under all further relative commands
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The two adjacent rests, first low response and the identifications that persist under all further relative commands. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_admits_both_orders_and_recovers_the_earlier_readings_by_repetition

set_option autoImplicit false

namespace Seeker.Response284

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

abbrev Three := Stage × Stage × Stage

def withdraw : List Bool := [true,false]

def earlyStage := play withdraw (held 1)

def starts : Three := (held 0,held 1,earlyStage)

def drive (v : List Bool) (r : Three) : Three :=
  (play v r.1,play v r.2.1,play v r.2.2)

def separate (r : Three) : Prop :=
  r.1 ≠ twin r.1 ∧ r.2.1 ≠ twin r.2.1 ∧ r.2.2 ≠ twin r.2.2 ∧ r.2.2 ≠ twin r.1

def updates : List Bool → ℕ
  | [] => 0
  | true::u => updates u
  | false::u => updates u + 1

abbrev Idx := Fin 35

/-- Columns are the three eight-bit patterns, depth, then outcome and
    child under low and high. Zero outcome advances. Outcomes 1 to 4
    identify the corresponding pair in separate. -/
def data : Idx → ℕ × ℕ × ℕ × ℕ × (ℕ × Idx) × (ℕ × Idx) :=
  ![(73,138,154,0,(0,1),(0,2)),
    (73,138,146,1,(0,3),(0,4)),
    (72,154,130,1,(0,5),(0,6)),
    (73,138,150,2,(4,0),(4,0)),
    (72,154,134,2,(4,0),(4,0)),
    (75,130,190,2,(0,7),(3,0)),
    (74,146,174,2,(0,8),(3,0)),
    (9,174,16,3,(2,0),(0,9)),
    (11,134,16,3,(0,10),(0,11)),
    (200,16,198,4,(4,0),(4,0)),
    (153,164,215,4,(3,0),(3,0)),
    (136,180,198,4,(0,12),(0,13)),
    (154,4,36,5,(0,14),(0,15)),
    (138,20,36,5,(0,16),(4,0)),
    (146,228,117,6,(0,17),(0,18)),
    (130,245,100,6,(2,0),(2,0)),
    (154,196,117,6,(0,19),(0,20)),
    (150,36,65,7,(0,21),(0,22)),
    (134,36,64,7,(0,23),(0,24)),
    (146,36,65,7,(4,0),(4,0)),
    (130,36,64,7,(4,0),(4,0)),
    (148,100,105,8,(4,0),(4,0)),
    (132,117,104,8,(4,0),(4,0)),
    (180,100,111,8,(0,25),(3,0)),
    (164,117,110,8,(0,26),(3,0)),
    (20,100,1,9,(0,27),(0,28)),
    (52,64,1,9,(0,29),(0,30)),
    (213,100,249,10,(1,0),(1,0)),
    (196,101,232,10,(4,0),(4,0)),
    (85,110,249,10,(2,0),(3,0)),
    (68,111,232,10,(2,0),(0,31)),
    (100,1,10,11,(0,32),(4,0)),
    (101,232,155,12,(0,33),(0,34)),
    (97,10,144,13,(4,0),(4,0)),
    (96,10,128,13,(4,0),(4,0))]

def depth (i : Idx) := (data i).2.2.2.1

def edge (b : Bool) (i : Idx) : ℕ × Idx :=
  if b then (data i).2.2.2.2.2 else (data i).2.2.2.2.1

def unpack (n : ℕ) (j : Fin 8) : Bool := n.testBit j.val

def row (b : Bool) (i : Idx) : Three :=
  ((b,unpack (data i).1),(!b,unpack (data i).2.1),(b,unpack (data i).2.2.1))

def live (r : Three) (n : ℕ) : Prop := ∃ b i, r = row b i ∧ n = depth i

def test (b : Bool) (i : Idx) (j : Fin 8) : Bool :=
  let t := drive [false] (row b i)
  let d := edge b i
  let y := row b d.2
  match d.1 with
  | 0 => t.1.2 j == y.1.2 j && t.2.1.2 j == y.2.1.2 j &&
          t.2.2.2 j == y.2.2.2 j && depth i + 1 == depth d.2
  | 1 => t.1.2 j == t.1.2 (mate j)
  | 2 => t.2.1.2 j == t.2.1.2 (mate j)
  | 3 => t.2.2.2 j == t.2.2.2 (mate j)
  | _ => t.2.2.2 j == t.1.2 (mate j)

def atRest (r : Stage) : Bool := decide (∀ i, eightStep r.1 r.2 i = r.2 i)

def finalTest (b : Bool) (i : Idx) : Bool :=
  let r := row b i
  !(atRest r.1 && atRest r.2.1) || (!b && (i == 0 || i == 1 || i == 3 || i == 21))

end Seeker.Response284

/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_TheAdmittedChoicesOfWhichJointInformationToKeepAfterTheTwoPortExperiment
title: Four original mark wires for retaining either integer pair of numbers, both or neither
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: Four original mark wires for retaining either integer pair of numbers, both or neither. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoIntegerPartsOfARawJointAndStabilityOfIndistinguishability
import Theorems.Thm_APFSeeker_the_original_serving_trial_retains_both_signed_ports_and_distinguishes_the_two_controls
import Theorems.Thm_APFSeeker_on_the_lit_receiver_the_eighteen_cell_tests_determine_the_complete_paid_future_at_fixed_grid_and_book

set_option autoImplicit false

namespace Seeker.Close318

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

abbrev Keep := Bool → Bool

def pin (d : Bool) (i : Fin 2) (neg : Bool) : Fin 18 :=
  ⟨(if d then 4 else 0) + 2*i.val + (if neg then 1 else 0), by split_ifs <;> omega⟩

def gate (k : Keep) (d : Bool) (i : Fin 2) (neg : Bool) : Expr :=
  let a := if d then 2 else 0
  if k d then
    if neg then allOf (tap (a+1) i 0) (.cross (tap a i 0))
    else allOf (tap a i 0) (.cross (tap (a+1) i 0))
  else .blank

def chooseWire (k : Keep) : Lead :=
  (fun _ => .cross .blank, fun r =>
    if r.val < 8 then gate k (decide (4 ≤ r.val))
      ⟨(r.val/2)%2, by omega⟩ (decide (r.val%2 = 1))
    else .blank)

def storeAt (k : Keep) (t : Room) : Room := runAt (chooseWire k) t
def finishAt (k : Keep) (s : Room) := storeAt k (last s)
def history (k : Keep) (w : Local) : Local := (run w false true).append (wireAt (chooseWire k))

def bit (t : Room) (j : Fin 18) := value (t.2.2 j)

def future (C : NNReal) (x : Room) (u v : Local) : Prop :=
  ∀ {a : Ctx} (w : Word Fr gTwo a),
    InClass C gTwo x ⟨a,u.append w⟩ ↔ InClass C gTwo x ⟨a,v.append w⟩

def only (d : Bool) : Keep := fun j => decide (j = d)

end Seeker.Close318

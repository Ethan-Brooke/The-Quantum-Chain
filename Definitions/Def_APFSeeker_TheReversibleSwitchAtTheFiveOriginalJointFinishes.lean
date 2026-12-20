/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_TheReversibleSwitchAtTheFiveOriginalJointFinishes
title: The same mark wire acts on the five retained joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: The same mark wire acts on the five retained joint readings. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_free_wires_that_restore_profiles_are_holds_of_the_original_b01_objects_in_both_directions
import Theorems.Thm_APFSeeker_the_097_certificate_at_the_physical_representative_with_the_original_alignment_service_and_whole_three_key_bill
import Definitions.Def_APFSeeker_AConditionalTurnOnTheHeldRingAndItsTwoOppositePairs

set_option autoImplicit false

namespace Seeker.Persistence307
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)

def a : D := (false,false)
def b : D := (true,false)
def c : D := (true,true)
def d : D := (false,true)

/-- A controlled complement on gate 4. Variables 15 and 19 are cells 13 and 17
after the two listed cells. No setting or history label enters this expression. -/
def wire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 4 then Fiber220.toggle (.cross (.beside (.var 15) (.var 19))) (.var 6)
    else .var (2 + j.val))

def pulse : LocalWord := instruction wire
def contact (x : Room) : Room := push wire x
def change (m : Memory) : Memory := runWire twoModulators.dims wire m
def finish (x y : D) := flatFinish (packed97 x y)
def path (x y : D) := (Chain097.history97 x y).append pulse

/-- Representatives of the exchanged classes. Used for comparison only. -/
def target (x y : D) : D × D :=
  if group97 x then (if y = a then (b,a) else (x,y)) else (a,a)

def targetRoom (x y : D) := finish (target x y).1 (target x y).2
def targetJoint (x y : D) := joint97 (target x y).1 (target x y).2
def source (x y : D) := tallyN (testedAt97 x y)

def paid (C : NNReal) (hr : Respects C) (x : Room) (w : LocalWord) (z : Room) : Prop :=
  Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
  charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
  (∀ {h : Ctx} (q : Word Fr gTwo h), InClass C gTwo x ⟨h,w.append q⟩ ↔
    (∃ r, Executes step q z r) ∧ calibration gTwo (keys ∪ resource gTwo ⟨h,q⟩) ≤ cap C gTwo)

end Seeker.Persistence307

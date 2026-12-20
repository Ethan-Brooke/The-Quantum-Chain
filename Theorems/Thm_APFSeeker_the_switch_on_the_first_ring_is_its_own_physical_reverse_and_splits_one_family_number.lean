/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_the_switch_on_the_first_ring_is_its_own_physical_reverse_and_splits_one_family_number
title: A self-inverse physical hold separates two balanced families
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: Use the actual pulse of Seeker 220. Its square agrees on every room. This does not imply descent of its additive tally action through the number.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_free_wires_that_restore_profiles_are_holds_of_the_original_b01_objects_in_both_directions
import Theorems.Thm_APFSeeker_the_two_member_tests_and_the_whole_spent_union_on_original_service

set_option autoImplicit false

namespace Seeker.Physical305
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

open Seeker.Return304
open APFPaper5.K2 (ExecutesAs)

variable {C : NNReal}


open APFOccupant.AnyRings

private theorem toggleBack (a x : Bool) :
    let f := fun b => !( !(a || b) || !(!a || !b))
    f (f x) = x := by
  cases a <;> cases x <;> rfl

theorem pulseTwice (x : Room) :
    agrees (push Fiber220.switch (push Fiber220.switch x)) x := by
  change agrees (g := gTwo) (x.1,Fiber220.change (Fiber220.change x.2)) x
  refine ⟨rfl,?_,?_⟩
  · intro i
    exact congrArg value (congrFun
      ((Fiber220.listed (Fiber220.change x.2)).trans (Fiber220.listed x.2)) i)
  · intro i
    fin_cases i <;> first
    | rfl
    | exact toggleBack (!(!value (x.2.1 0) || value (x.2.2 4))) (value (x.2.2 0))
    | exact toggleBack (!(!value (x.2.1 0) || value (x.2.2 4))) (value (x.2.2 5))
    | exact toggleBack (!(!value (x.2.1 0) || value (x.2.2 4))) (value (x.2.2 6))
    | exact toggleBack (!(!value (x.2.1 0) || value (x.2.2 4))) (value (x.2.2 7))
    | exact toggleBack (!(!value (x.2.1 0) || value (x.2.2 4))) (value (x.2.2 8))

theorem pulseHold (hr : Respects C) :
    holdsOnOriginal hr Fiber220.pulse ∧ reversesOnOriginal C Fiber220.pulse Fiber220.pulse ∧
    (∀ x y : Room, project C (push Fiber220.switch x) = project C (push Fiber220.switch y) ↔
      project C x = project C y) ∧
    Function.Involutive Fiber220.action ∧
    (∀ t u, Fiber220.action (t + u) = Fiber220.action t + Fiber220.action u) ∧
    ¬ (∀ t u, numN t = numN u → numN (Fiber220.action t) = numN (Fiber220.action u)) := by
  have fee : charge (instruction Fiber220.switch) = ∅ := Fiber220.free
  obtain ⟨rev,_,hold,_⟩ := bothHolds hr fee fee pulseTwice pulseTwice
  refine ⟨hold,rev,?_,Fiber220.reversible,Fiber220.additive,
    fun h => Fiber220.splits (h _ _ Fiber220.oneNumber)⟩
  obtain ⟨f,_,ev⟩ := action C fee
  have undo (x : Room) : f (project C (push Fiber220.switch x)) = project C x :=
    (ev _).trans (sameObject.mpr (agree_gives_same_profile C _ _ (pulseTwice x)))
  intro x y
  exact ⟨fun eq => (undo x).symm.trans ((congrArg f eq).trans (undo y)),
    fun eq => descends fee (sameObject.mp eq)⟩

end Seeker.Physical305

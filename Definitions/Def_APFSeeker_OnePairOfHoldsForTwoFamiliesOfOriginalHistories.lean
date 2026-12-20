/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_OnePairOfHoldsForTwoFamiliesOfOriginalHistories
title: One pair of physical holds for all the given histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: The same fixed pair acts on every profile. Forward and reverse representatives must also execute on the original histories with the entire task, bill and all suffix tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_free_wires_that_restore_profiles_are_holds_of_the_original_b01_objects_in_both_directions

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


/-- Each direction starts from the actual earlier or later history.
The reverse starts from the original interval's result, even when
the new forward representative would have left different raw syntax. -/
def pairFor {I : Type} (hr : Respects C) (b : Bool) (p q : I → LocalWord)
    (x y : I → Room) : Prop :=
  ∃ u v : Wire twoModulators.dims,
    charge (instruction u) = ∅ ∧ charge (instruction v) = ∅ ∧
    reversesOnOriginal C (instruction u) (instruction v) ∧
    reversesOnOriginal C (instruction v) (instruction u) ∧
    holdsOnOriginal hr (instruction u) ∧ holdsOnOriginal hr (instruction v) ∧
    (∀ r : Room, agrees (push v (push u r)) r ∧ agrees (push u (push v r)) r) ∧
    ∀ i, (Executes step (instruction u) (x i) (push u (x i)) ∧
      restored C hr b (q i) ((p i).append (instruction u)) (y i) (push u (x i))) ∧
      (Executes step (instruction v) (y i) (push v (y i)) ∧
      restored C hr b (p i) ((q i).append (instruction v)) (x i) (push v (y i)))

end Seeker.Physical305

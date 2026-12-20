/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_two_free_wires_that_restore_profiles_are_holds_of_the_original_b01_objects_in_both_directions
title: The unchanged hold test on physical objects
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: Apply both K2 predicates to the original B01 quotient. Every listed distinction is allowed, and the reverse is itself a hold. The words and their full kept sets are unchanged.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_profile_after_a_free_wire_is_read_by_prefixing_that_wire_to_each_test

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


variable {u v : Wire twoModulators.dims}

theorem allStates (C : NNReal) (fee : charge (instruction u) = ∅) :
    ∀ a : State C gTwo, accepts C gTwo a ⟨gTwo,instruction u⟩ := by
  intro a
  exact Quot.inductionOn a (fun x => admitted C _ fee x)

theorem noKeys (fee : charge (instruction u) = ∅) :
    KeepsNoRecord (Record := Rec) keeps (instruction u) := by
  intro j
  change j ∉ charge (instruction u)
  rw [fee]
  exact Finset.notMem_empty _

theorem inverse (C : NNReal)
    (fee : charge (instruction u) = ∅) (cost : charge (instruction v) = ∅)
    (vu : ∀ x, InClass C gTwo (push v (push u x)) = InClass C gTwo x)
    (uv : ∀ x, InClass C gTwo (push u (push v x)) = InClass C gTwo x) :
    reversesOnOriginal C (instruction u) (instruction v) := by
  obtain ⟨f,run,first⟩ := action C fee
  obtain ⟨g,back,last⟩ := action C cost
  refine ⟨allStates C cost,noKeys cost,f,g,run,back,?_,?_⟩
  · intro a
    refine Quot.inductionOn a ?_
    intro x
    change g (f (project C x)) = project C x
    rw [first,last]
    exact sameObject.mpr (vu x)
  · intro a
    refine Quot.inductionOn a ?_
    intro x
    change f (g (project C x)) = project C x
    rw [last,first]
    exact sameObject.mpr (uv x)

theorem asHold (hr : Respects C)
    (fee : charge (instruction u) = ∅)
    (back : reversesOnOriginal C (instruction u) (instruction v)) :
    holdsOnOriginal hr (instruction u) := by
  obtain ⟨f,run,first⟩ := action C fee
  intro ι list G
  refine ⟨⟨allStates C fee,f,run,?_,fun _ _ => rfl⟩,noKeys fee,instruction v,back⟩
  intro i a
  refine Quot.inductionOn a ?_
  intro x
  change reading hr (list i) (f (project C x)) = xor false (reading hr (list i) (project C x))
  rw [first,Bool.false_xor]
  exact a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
      gTwo (instruction u) x _ fee (runOne u x) (list i).val (list i).property

theorem bothHolds (hr : Respects C)
    (fee : charge (instruction u) = ∅) (cost : charge (instruction v) = ∅)
    (vu : ∀ x, agrees (push v (push u x)) x)
    (uv : ∀ x, agrees (push u (push v x)) x) :
    reversesOnOriginal C (instruction u) (instruction v) ∧
    reversesOnOriginal C (instruction v) (instruction u) ∧
    holdsOnOriginal hr (instruction u) ∧ holdsOnOriginal hr (instruction v) := by
  have a := inverse C fee cost (fun x => agree_gives_same_profile C _ _ (vu x))
    (fun x => agree_gives_same_profile C _ _ (uv x))
  have b := inverse C cost fee (fun x => agree_gives_same_profile C _ _ (uv x))
    (fun x => agree_gives_same_profile C _ _ (vu x))
  exact ⟨a,b,asHold hr fee a,asHold hr cost b⟩

end Seeker.Physical305

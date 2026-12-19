/-
APF Foundation Ledger — private research, Seeker 303
name: APFSeeker_both_original_signs_reenter_with_the_actual_three_keys
title: Re-entry with the receiver's own records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, master 9b4beede and Seeker 302.
statement: The existing HeldOnD on both physical signs holds through every iterate. A pointwise separation condition would let the reading-level return restore a profile.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_both_wires_are_the_same_pair_of_knocks_on_every_settled_ring

set_option autoImplicit false

namespace Seeker.Reentry303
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

variable {C : NNReal} {n : Fin 4}

/-- Crossing suffices for the same reading after two applications, whatever
the choice of records. This implication does not identify states. -/
theorem twiceAt {X : Type*} {f : X → X} {r : X → Bool} {x : X}
    (cross : ReEnters (fun i => r (f^[i] x))) :
    r (f (f x)) = r x := by
  have a : r (f x) = !r x := by
    have e := cross 0
    change r (f x) = value (Form.cross (normal (r x))) at e
    rw [e]
    cases r x <;> rfl
  have b : r (f (f x)) = !r (f x) := by
    have e := cross 1
    change r (f (f x)) = value (Form.cross (normal (r (f x)))) at e
    rw [e]
    cases r (f x) <;> rfl
  rw [b,a,Bool.not_not]

/-- The separation hypothesis is only about the chosen observations at
the start and the second visit. It is not a record completeness axiom. -/
theorem ifSeparated {X I P : Type*} {x : X} {f : X → X}
    (r : I → X → Bool) (profile : X → P)
    (cross : ∀ i, ReEnters (fun t => r i (f^[t] x)))
    (distinguish : profile (f (f x)) ≠ profile x →
      ∃ i, r i (f (f x)) ≠ r i x) : profile (f (f x)) = profile x := by
  by_contra h
  obtain ⟨i,e⟩ := distinguish h
  exact e (twiceAt (r := r i) (f := f) (x := x) (cross i))

theorem crosses (j : Bool) (s : Room) :
    signsAt j (advance true s) = !signsAt j s := by
  cases j <;> rfl

/-- Each key allows a room precisely when every original task it reads
agrees with its reading at the actual cut. -/
theorem exactTrace (hr : Respects C) (b : Bool) (p : LocalWord) (x : Room)
    (done : Complete C hr b p x) (j : Bool) :
    let allowed := fun (r : Rec gTwo) (y : Room) =>
      ∀ t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo),
        Reads gTwo r (Retarget.tasks C hr gTwo t).val →
        t.val (APFB01.physicalClass (InClass C gTwo) y) =
        t.val (APFB01.physicalClass (InClass C gTwo) x)
    HeldOnD signsAt allowed keys (advance true) j x := by
  intro allowed
  constructor
  · intro k r hrk t seen
    obtain ⟨z,go⟩ := meetings true k x
    exact afterPrior C hr p _ done.1 z go t ⟨r,by rw [done.2.2.2.1]; exact hrk,seen⟩
  · intro k
    change signsAt j ((advance true)^[k+1] x) =
      value (Form.cross (normal (signsAt j ((advance true)^[k] x))))
    rw [Function.iterate_succ_apply',crosses]
    cases signsAt j ((advance true)^[k] x) <;> rfl

end Seeker.Reentry303

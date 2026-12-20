/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_a_merger_excludes_every_reversible_representative_while_both_exchanges_are_the_same_hold
title: Both exchanges give one physical hold and no hold can reproduce a merger
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: Original B01 states, same admitted words and the same resource rule. Project execution in one direction for arbitrary words. No reflection of arbitrary projected paths is assumed.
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


theorem forwardImage (C : NNReal) {g h : Ctx} {w : Word Fr g h} {x : St g} {y : St h}
    (a : Executes step w x y) : Executes (imageStep C) w (project C x) (project C y) := by
  induction w with
  | nil =>
    change x = y at a
    exact congrArg (project C) a
  | cons f w ih =>
    obtain ⟨z,hf,hw⟩ := a
    exact ⟨project C z,⟨x,z,hf,rfl,rfl⟩,ih hw⟩

/-- Even a representative matching on just these two inputs is impossible. -/
theorem incompatible {x y : Bool → Room}
    (sep : InClass C gTwo (x true) ≠ InClass C gTwo (x false))
    (merged : InClass C gTwo (y true) = InClass C gTwo (y false))
    (a r : LocalWord) (run : ∀ v, Executes (imageStep C) a
      (project C (x v)) (project C (y v))) : ¬ reversesOnOriginal C a r := by
  rintro ⟨_,_,f,g,hf,_,gf,_⟩
  have law (v : Bool) : g (project C (y v)) = project C (x v) := by
    rw [(hf _ _).mp (run v),gf]
  apply sep
  apply sameObject.mp
  exact (law true).symm.trans ((congrArg g (sameObject.mpr merged)).trans (law false))

/-- The very wire that fails the all-raw reverse passes K2 on physical states.
The two implementations can also undo one another there. -/
theorem exchanges (hr : Respects C) :
    (∀ a z : State C gTwo,
      Executes (imageStep C) (instruction wrapped) a z ↔
      Executes (imageStep C) (once false) a z) ∧
    holdsOnOriginal hr (instruction wrapped) ∧ holdsOnOriginal hr (once false) ∧
    reversesOnOriginal C (instruction wrapped) (instruction wrapped) ∧
    reversesOnOriginal C (instruction wrapped) (once false) ∧
    reversesOnOriginal C (once false) (instruction wrapped) ∧
    (∀ r : LocalWord, ¬ IsAdmittedReverse (Record := Rec) (Raw := St)
      (InClass C) keeps step (instruction wrapped) r) := by
  have fee : charge (instruction (wiring false)) = ∅ := Reentry303.free false
  have eq (x : Room) : project C (push wrapped x) = project C (push (wiring false) x) :=
    sameObject.mpr (agree_gives_same_profile C _ _ (turnMatch x).2.2.1)
  have vu (x : Room) :
      InClass C gTwo (push (wiring false) (push wrapped x)) = InClass C gTwo x := by
    apply sameObject.mp
    exact (descends fee (sameObject.mp (eq x))).trans
      (congrArg (project C (g := gTwo)) (reverseRaw x))
  have uv (x : Room) :
      InClass C gTwo (push wrapped (push (wiring false) x)) = InClass C gTwo x :=
    sameObject.mp ((eq (push (wiring false) x)).trans
      (congrArg (project C (g := gTwo)) (reverseRaw x)))
  have left := inverse C turnCost fee vu uv
  have right := inverse C fee turnCost uv vu
  have pair := bothHolds hr turnCost turnCost agreeTurns agreeTurns
  refine ⟨?_,pair.2.2.1,asHold hr fee right,pair.1,left,right,neverRaw C⟩
  intro a z
  refine Quot.inductionOn a ?_
  intro x
  exact (lifted turnCost x z).trans ((iff_of_eq
    (congrArg (fun b => z = b) (eq x))).trans (lifted fee x z).symm)

end Seeker.Physical305

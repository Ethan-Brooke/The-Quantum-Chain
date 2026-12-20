/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_the_original_profile_after_a_free_wire_is_read_by_prefixing_that_wire_to_each_test
title: The full continuation profile after a free wire
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: Prepending the wire changes no continuation price. Every projected execution of this instruction lifts from the given representative, with a unique physical result.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OriginalContinuationClassesAndTheImageOfANativeStep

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


theorem sameObject {g : Ctx} {x y : St g} :
    project C x = project C y ↔ InClass C g x = InClass C g y := by
  exact ⟨fun eq => congrArg (accepts C g) eq,fun eq => Quot.sound eq⟩

theorem freePrefix (C : NNReal) {u : Wire twoModulators.dims} (fee : charge (instruction u) = ∅)
    (x : Room) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo x ⟨g,(instruction u).append w⟩ ↔
      InClass C gTwo (push u x) ⟨g,w⟩ := by
  change ((∃ z, Executes step ((instruction u).append w) x z) ∧
    calibration gTwo (charge ((instruction u).append w)) ≤ cap C gTwo) ↔ _
  rw [charge_append,fee,Finset.empty_union]
  constructor
  · rintro ⟨⟨z,h⟩,cost⟩
    obtain ⟨y,a,b⟩ := (executes_append step _ _ _ _).mp h
    rw [(runsWire u x y).mp a] at b
    exact ⟨⟨z,b⟩,cost⟩
  · rintro ⟨⟨z,h⟩,cost⟩
    exact ⟨⟨z,(executes_append step _ _ _ _).mpr ⟨_,runOne u x,h⟩⟩,cost⟩

theorem descends {u : Wire twoModulators.dims} (fee : charge (instruction u) = ∅)
    {x y : Room} (h : InClass C gTwo x = InClass C gTwo y) :
    project C (push u x) = project C (push u y) := by
  apply sameObject.mpr
  funext w
  obtain ⟨g,w⟩ := w
  exact propext ((freePrefix C fee x w).symm.trans
    ((iff_of_eq (congrFun h ⟨g,(instruction u).append w⟩)).trans (freePrefix C fee y w)))

/-- Every projected endpoint is reached from the very representative given. -/
theorem lifted {u : Wire twoModulators.dims} (fee : charge (instruction u) = ∅)
    (x : Room) (z : State C gTwo) :
    Executes (imageStep C) (instruction u) (project C x) z ↔
      z = project C (push u x) := by
  constructor
  · rintro ⟨a,⟨s,t,f,hs,ht⟩,rfl⟩
    have e : t = push u s := f.2
    exact ht.symm.trans ((congrArg (project C (g := gTwo)) e).trans
      (descends fee (sameObject.mp hs)))
  · rintro rfl
    exact ⟨_,⟨x,push u x,⟨trivial,rfl⟩,rfl,rfl⟩,rfl⟩

theorem action (C : NNReal) {u : Wire twoModulators.dims} (fee : charge (instruction u) = ∅) :
    ∃ h : State C gTwo → State C gTwo, ExecutesAs (imageStep C) (instruction u) h ∧
      ∀ x : Room, h (project C x) = project C (push u x) := by
  refine ⟨Quot.lift (fun x : Room => project C (push u x))
    (fun _ _ e => descends fee e),?_,fun _ => rfl⟩
  intro a
  exact Quot.inductionOn a (fun x => lifted fee x)

end Seeker.Physical305

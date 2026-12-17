/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_the_original_service_runs_through_both_neighboring_cuts_before_its_first_record
title: Both neighboring cuts occur before the original paid writer on the actual full service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: Both neighboring cuts occur before the original paid writer on the actual full service. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoNeighboringSitesBeforeTheOriginalPairWrite

set_option autoImplicit false

namespace Seeker.Neighbors199

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField tickSecond zeroJ)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFSib.Undoing (Raw famSum splitA splitB)
open APFSib.Links (trueFrom)

open Seeker.TickOrbit101 (tick)

theorem wordCuts (b : Bool) :
    Coupling.motion = throughFive.append (.single (tick .third)) ∧
    Executes step throughFour (launch b) (four b) ∧
    step early late (tick .second) (four b) (five b) ∧
    Executes step throughFive (launch b) (five b) ∧
    step late gTwo (tick .third) (five b) (six b) ∧
    Executes step Coupling.motion (launch b) (six b) := by
  have a : Executes step throughFour (launch b) (four b) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have d : step early late (tick .second) (four b) (five b) := ⟨trivial,rfl⟩
  have e : step late gTwo (tick .third) (five b) (six b) := ⟨trivial,rfl⟩
  have l := (executes_append step throughFour (.single (tick .second)) (launch b)
    (five b)).mpr ⟨_,a,_,d,rfl⟩
  exact ⟨rfl,a,d,l,e,(executes_append step throughFive (.single (tick .third))
    (launch b) (six b)).mpr ⟨_,l,_,e,rfl⟩⟩

theorem emptyBefore (b : Bool) :
    charge throughFour = ∅ ∧ charge throughFive = ∅ ∧ charge Coupling.motion = ∅ ∧
    (∀ k, (four b).1.1 k = false) ∧ (∀ k, (five b).1.1 k = false) ∧
    (∀ k, (six b).1.1 k = false) := by
  refine ⟨?_,?_,Coupling.cost.1,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ <;>
    simp [throughFive,throughFour,Coupling.three,tick,charge,Word.append,Word.single,
      keptByFragments,keptFrag,TiedGrid.kf]

theorem cutsPaid (C : NNReal) (b : Bool) :
    InClass C gTwo (launch b) ⟨early,throughFour⟩ ∧
    InClass C gTwo (launch b) ⟨late,throughFive⟩ ∧
    InClass C gTwo (launch b) ⟨gTwo,Coupling.motion⟩ := by
  obtain ⟨_,x,_,y,_,z⟩ := wordCuts b
  obtain ⟨a,d,e,_⟩ := emptyBefore b
  refine ⟨⟨⟨_,x⟩,?_⟩,⟨⟨_,y⟩,?_⟩,⟨⟨_,z⟩,?_⟩⟩
  · change calibration gTwo (charge throughFour) ≤ cap C gTwo
    simp [a,calibration]
  · change calibration gTwo (charge throughFive) ≤ cap C gTwo
    simp [d,calibration]
  · change calibration gTwo (charge Coupling.motion) ≤ cap C gTwo
    simp [e,calibration]

theorem matchesCut (b : Bool) (h : Executes step Coupling.motion (launch b) (flatCut b named83)) :
    six b = flatCut b named83 := by
  obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,eq⟩ := h
  exact eq

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ six b = flatCut b named83 ∧
    step gTwo gTwo (writer site) (six b) (flatWrite named83) ∧
    Complete C hr b Coupling.trial (flatFinish named83) := by
  obtain ⟨_,_,_,ad,go,m,_,write,_,_,_,full,_⟩ := Domain089.namedFirst89 C hc hr b
  have eq := matchesCut b m
  have bound := ad.2
  change calibration gTwo (charge Coupling.trial) ≤ cap C gTwo at bound
  rw [Coupling.cost.2.1] at bound
  exact ⟨(HeldGrid138.named C hc hr b 0).1,eq,eq.symm ▸ write,
    Time185.chargeAtEnd C hr b _ _ go full Coupling.cost.2.1 bound⟩

end Seeker.Neighbors199

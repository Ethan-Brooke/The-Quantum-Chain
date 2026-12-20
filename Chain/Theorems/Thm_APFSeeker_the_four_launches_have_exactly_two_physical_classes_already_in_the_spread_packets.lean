/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_the_four_launches_have_exactly_two_physical_classes_already_in_the_spread_packets
title: The matching bit classifies both the focal launch and the earlier physical packet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: The matching bit classifies both the focal launch and the earlier physical packet. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_reversed_factors_have_identical_continuations_under_every_typed_native_word
import Theorems.Thm_APFSeeker_one_earlier_field_cannot_choose_between_matching_and_crossed_physical_launches
import Theorems.Thm_APFSeeker_a_spread_field_reaches_the_original_launch_class_and_serves_the_entire_task_at_three_keys

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

open APFOne.CornerScalar (state field joint num)
open Seeker.FieldLap130 (lap)

theorem classes (C : NNReal) (hc : 1 ≤ C) (i j k l : Bool) :
    Return.cls C (cross i j) = Return.cls C (cross k l) ↔ (i = j ↔ k = l) := by
  constructor
  · intro eq
    exact (matching C hc i j (s := cross i j) rfl).symm.trans (matching C hc k l eq)
  · intro same
    have e := invariant C 0 (cross i j)
    rw [reverseBoth] at e
    have alt : (i = k ∧ j = l) ∨ ((!i) = k ∧ (!j) = l) := by
      revert same
      cases i <;> cases j <;> cases k <;> cases l <;> decide
    rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact e.symm

theorem liftBack (d : ℤ) (x : Room) :
    partner (d-3) (prior x) = prior (partner d x) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change conjugate (d-3) (packet x.1.2) = packet (conjugate d x.1.2)
  apply (uniquePacket _ _).mp
  unfold LoadedInlet.fly
  rw [conjugateSecond,conjugateSecond,conjugateSecond,show d-3+1+1+1 = d by ring]
  change conjugate d (LoadedInlet.fly (packet x.1.2)) = _
  rw [deliver]
  funext p q
  simp only [conjugate,field]
  cases stripe d p q <;> simp [bar,joint,num,TwoWays.cmul]

theorem reflectedPrior (C : NNReal) (i j : Bool) :
    Return.cls C (prior (cross (!i) (!j))) = Return.cls C (prior (cross i j)) := by
  rw [← reverseBoth,← liftBack]
  exact invariant _ _ _

end Seeker.Source242

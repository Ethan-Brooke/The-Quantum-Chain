/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_the_three_answers_are_equivalent_to_paid_separation_of_all_proposed_joint_outputs
title: The companion tally identities for the paid separation criterion on all original outputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: The companion tally identities for the paid separation criterion on all original outputs. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_three_joint_answers_suffice_for_the_whole_original_preparation_family
import Theorems.Thm_APFSeeker_no_paid_future_separates_three_original_trials_for_the_way_test

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

theorem sameTally (y : D) :
    tally north y = tally south y ∧ tally east y = tally west y := by
  have e (x : D) : tally x y = waysN (toN (Seeker.RingTest.state (Kin097.hit97 x),Seeker.RingTest.state y)) +
      waysN (toN (Seeker.RingTest.state (Kin097.hit97 (rev x)),Seeker.RingTest.state (J y))) := by
    unfold tally
    rw [Kin097.testedList97]
    simp only [tallyN,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have flipSum (a b c d : D) :
      waysN (toN (RingTest.state a,RingTest.state c)) +
        waysN (toN (RingTest.state b,RingTest.state d)) =
      waysN (toN (RingTest.state b,RingTest.state c)) +
        waysN (toN (RingTest.state a,RingTest.state d)) := by
    funext ⟨i,s⟩
    fin_cases i
    · exact add_comm _ _
    · rfl
  constructor
  · exact (e north).trans ((flipSum north south y (J y)).trans (e south).symm)
  · exact (e east).trans ((flipSum north west y (J y)).trans (e west).symm)

end Seeker.Joint306

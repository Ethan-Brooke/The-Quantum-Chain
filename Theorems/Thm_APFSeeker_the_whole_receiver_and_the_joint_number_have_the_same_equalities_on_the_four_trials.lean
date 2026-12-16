/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_the_whole_receiver_and_the_joint_number_have_the_same_equalities_on_the_four_trials
title: Equality of complete finishes is exactly equality of joint answers on these four trials
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: Equality of complete finishes is exactly equality of joint answers on these four trials. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_relay_members_on_the_reached_joint_have_no_common_individual_weight

set_option autoImplicit false

namespace Seeker.Joint203

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

theorem identicalBooks (e b d a : Bool) :
    (entry e b).1.1 = (entry d a).1.1 ∧ (entry e b).2 = (entry d a).2 ∧
    (joining e b).1.1 = (joining d a).1.1 ∧ (joining e b).2 = (joining d a).2 ∧
    (finish e).1.1 = (finish d).1.1 ∧ (finish e).2 = (finish d).2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem answerIff (e b d a : Bool) : answer e b = answer d a ↔ e = d := by
  rw [twoValues,twoValues]
  cases e <;> cases d <;> decide

theorem tag (e b : Bool) : (answer e b).1 ≠ blank ↔ e = true := by
  rw [twoValues]
  cases e <;> decide

theorem different : finish true ≠ finish false := by
  have v : live ⟨1,1,-1⟩ = ⟨256,0,0,0⟩ := by decide +kernel
  intro h
  have a := congrArg (fun x : Room => x.1.2 site ⟨1,1,-1⟩) h
  change TwoWays.pairOf (shape true site) (live ⟨1,1,-1⟩) =
    TwoWays.pairOf (shape false site) (live ⟨1,1,-1⟩) at a
  rw [atHome.1,atHome.2,v] at a
  revert a
  decide

theorem whole (e b d a : Bool) : finish e = finish d ↔ answer e b = answer d a := by
  rw [answerIff]
  constructor
  · cases e <;> cases d
    · exact fun _ => rfl
    · exact fun h => (different h.symm).elim
    · exact fun h => (different h).elim
    · exact fun _ => rfl
  · exact congrArg finish

theorem beforeErasure (e : Bool) : (joining e true).1.2 ≠ (joining e false).1.2 := by
  intro h
  have g := wholeTick 1 (show tickSecond 1 (entry e true).1.2 =
      tickSecond 1 (entry e false).1.2 from by
    change tickSecond 1 (pairF (shape e) (inbound true)) =
      tickSecond 1 (pairF (shape e) (inbound false))
    rw [TwoWaysGrid.the_rule_for_the_second_way_carries_a_pair_as_a_pair,
      TwoWaysGrid.the_rule_for_the_second_way_carries_a_pair_as_a_pair]
    exact h)
  have p : member e true true = member e false true := by
    unfold member
    rw [g]
  rw [membersHere,membersHere] at p
  cases e <;> revert p <;> decide

end Seeker.Joint203

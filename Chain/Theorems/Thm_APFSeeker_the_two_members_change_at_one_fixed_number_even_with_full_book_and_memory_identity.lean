/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_two_members_change_at_one_fixed_number_even_with_full_book_and_memory_identity
title: Both original histories have identical books and mark memory and agree on the joint value while their members differ
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: Both original histories have identical books and mark memory and agree on the joint value while their members differ. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoRelayFamiliesWithOneBookAndTheMakingAfterTheyMeet

set_option autoImplicit false

namespace Seeker.Shared202

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200 Seeker.Flanks201

open APFSib.Undoing (famSum)

theorem rowsA :
    field true hub site = (⟨0,-64,-64,0⟩,⟨0,0,0,0⟩) ∧
    field true hub north = (⟨64,0,0,64⟩,⟨0,0,0,0⟩) := by decide +kernel

theorem rowsB :
    field false hub site = (⟨0,0,-128,0⟩,⟨0,0,0,0⟩) ∧
    field false hub north = (⟨0,0,0,128⟩,⟨0,0,0,0⟩) := by decide +kernel

theorem parts :
    members (field true) = (⟨0,-64,64,0⟩,⟨0,-64,64,0⟩) ∧
    members (field false) = (⟨0,0,0,0⟩,⟨0,-128,128,0⟩) ∧
    ∀ b, members (field b) ≠ members (field (!b)) := by
  unfold members
  constructor
  · rw [rowsA.1,rowsA.2]
    rfl
  constructor
  · rw [rowsB.1,rowsB.2]
    rfl
  intro b
  cases b <;> simp only [Bool.not_true,Bool.not_false,rowsA.1,rowsA.2,rowsB.1,rowsB.2] <;> decide

theorem sum (b : Bool) :
    (meet b).1.2 hub middle = (⟨0,-128,128,0⟩,⟨0,0,0,0⟩) ∧
    ((meet b).1.2 hub middle).1 = famSum [(members (field b)).1,(members (field b)).2] := by
  have m : (meet b).1.2 hub middle =
      (APFSib.Links.trueFrom (MarkWorld.relay (field b hub site).1)
        (MarkWorld.relay (field b hub north).1),
      APFSib.Links.trueFrom (MarkWorld.relay (field b hub site).2)
        (MarkWorld.relay (field b hub north).2)) := rfl
  rw [m]
  cases b
  · rw [rowsB.1,rowsB.2,parts.2.1]
    exact ⟨rfl,rfl⟩
  · rw [rowsA.1,rowsA.2,parts.1]
    exact ⟨rfl,rfl⟩

theorem hidden :
    (meet true).1.1 = (meet false).1.1 ∧ (meet true).2 = (meet false).2 ∧
    (meet true).1.2 hub middle = (meet false).1.2 hub middle ∧
    (meet true).1.2 ≠ (meet false).1.2 ∧
    (readEnd true).1.2 ≠ (readEnd false).1.2 := by
  have k : field true ≠ field false := fun h => parts.2.2 true (congrArg members h)
  exact ⟨rfl,rfl,(sum true).1.trans (sum false).1.symm,
    fun h => k (wholeTick 1 h),fun h => k (wholeLap h)⟩

end Seeker.Shared202

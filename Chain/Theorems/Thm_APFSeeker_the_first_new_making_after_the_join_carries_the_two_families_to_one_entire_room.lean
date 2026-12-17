/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_first_new_making_after_the_join_carries_the_two_families_to_one_entire_room
title: Reading the sixth address preserves the distinction and making it again gives exactly one full state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: Reading the sixth address preserves the distinction and making it again gives exactly one full state. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_filtered_flights_execute_on_the_same_book_and_restore_the_same_clock
import Theorems.Thm_APFSeeker_the_two_members_change_at_one_fixed_number_even_with_full_book_and_memory_identity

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

open APFPaper6.TwoWaysGrid (madeF madeSecondF)

theorem edge (b : Bool) :
    two (field b) hub fifthPlace = (⟨0,0,0,-256⟩,⟨0,0,0,0⟩) := by
  cases b <;> decide +kernel

theorem away {p : V3} (ne : p ≠ hub) (b : Bool) (q : V3) :
    two (field b) p q = zeroJ := by
  have z : ∀ v, move 5 again p v = zeroJ := elsewhere 5 _ ne
  cases b
  · have x : ∀ v, madePairF hub false (move 6 again) p v = zeroJ := by
      intro v
      simp [madePairF,onlyAtJ,ne]
    simp only [field,Bool.false_eq_true,if_false,two,right,tickSecond,MarkGrid.tickField,x]
    rfl
  · have x : ∀ v, madeF false fifthPlace false (move 5 again) p v = zeroJ := by
      intro v
      simp only [madeF,madeSecondF,z]
      split <;> rfl
    simp only [field,if_true,two,right,tickSecond,MarkGrid.tickField,x]
    rfl

theorem project (b : Bool) :
    madeF false fifthPlace false (two (field b)) = gathered := by
  funext p q
  simp only [madeF,madeSecondF,gathered,onlyAtJ]
  by_cases a : p = hub
  · subst p
    rw [edge]
    simp only [true_and]
    split <;> rfl
  · rw [away a]
    simp only [a,false_and,if_false]
    split <;> rfl

theorem applyMake (x : Room) (F : JField)
    (bit : x.1.1 fifthKey = true)
    (h : TwoWays.secondOpen false (two F hub fifthPlace))
    (p : madeF false fifthPlace false (two F) = gathered) :
    Executes step makeLap (carry x F) (carry x (tickSecond 0 gathered)) := by
  let t : St atTwo := ((x.1.1,two F),x.2)
  let u : St atTwo := ((x.1.1,gathered),x.2)
  have a : Executes step short (carry x F) t :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have m : step atTwo atTwo (.grid _ (.mk (0,2) false fifthPlace false)) t u := by
    refine ⟨⟨hub,h⟩,?_⟩
    change ((x.1.1,gathered),x.2) =
      ((Function.update x.1.1 fifthKey true,madeF false fifthPlace false (two F)),x.2)
    have k : Function.update x.1.1 fifthKey true = x.1.1 := by
      funext r
      by_cases e : r = fifthKey
      · rw [e,Function.update_self,bit]
      exact Function.update_of_ne e ..
    rw [p,k]
  unfold makeLap
  exact (executes_append step short _ _ _).mpr
    ⟨t,a,u,m,u,⟨bit,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem merge (b : Bool) : Executes step makeLap (flank b) common := by
  apply applyMake other (field b) paidP _ (project b)
  rw [edge]
  unfold TwoWays.secondOpen
  left
  exact Or.inr (by decide)

theorem onlyRead (b : Bool) : Executes step verifyFifth (flank b) (readEnd b) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨paidP,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

end Seeker.Shared202

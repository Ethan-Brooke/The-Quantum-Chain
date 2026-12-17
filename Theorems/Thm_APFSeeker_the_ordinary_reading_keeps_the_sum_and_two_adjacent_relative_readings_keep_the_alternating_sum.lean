/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_the_ordinary_reading_keeps_the_sum_and_two_adjacent_relative_readings_keep_the_alternating_sum
title: The ordinary recording leaves four total classes and two adjacent pairs alone still allow four relative classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: The ordinary recording leaves four total classes and two adjacent pairs alone still allow four relative classes.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_sign_returned_by_either_recorder_has_a_representative_with_the_second_input_at_rest

set_option autoImplicit false

namespace Seeker.Factor236

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235

theorem orderAC (a b c : Signs) : total a b c = total a c b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨r,s⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases r <;> cases s <;> decide

theorem orderBC (a b c : Signs) : total a b c = total b c a := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨r,s⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases r <;> cases s <;> decide

theorem totalAB (f : Signs → Bool) :
    ties (result false) (fun a b c => f (total a b c)) := by
  intro a b d e c h
  simp only [total,equalCode h]

theorem sumOnly (T : Question) :
    triangle (result false) T ↔ ∃ f : Signs → Bool, ∀ a b c, T a b c = f (total a b c) := by
  constructor
  · intro t
    exact ⟨fun a => T a origin origin,atOrigin t⟩
  · rintro ⟨f,k⟩
    have e : T = fun a b c => f (total a b c) := funext fun a => funext fun b => funext (k a b)
    rw [e]
    refine ⟨totalAB f,?_,?_⟩
    · intro a b i j c h
      exact (congrArg f (orderAC a c b)).trans
        ((totalAB f _ _ _ _ c h).trans (congrArg f (orderAC i j c)))
    · intro a b i j c h
      exact (congrArg f (orderBC c a b)).trans
        ((totalAB f _ _ _ _ c h).trans (congrArg f (orderBC c i j).symm))

theorem twoOrders (a b c : Signs) :
    alternating a b c = reducePair false (reducePair true a b) c := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨r,s⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases r <;> cases s <;> decide

theorem adjacentOnly (T : Question) :
    (ties (result true) T ∧ ties (result true) (bc T)) ↔
      ∃ f : Signs → Bool, ∀ a b c, T a b c = f (alternating a b c) := by
  constructor
  · rintro ⟨i,j⟩
    exact ⟨fun a => T a origin origin,fun a b c =>
      (throughOne j b c a).trans (throughOne i a (reducePair true b c) origin)⟩
  · rintro ⟨f,k⟩
    constructor
    · intro a b i j c h
      rw [k,k,twoOrders,twoOrders i j c,equalCode h]
    · intro a b i j c h
      unfold bc
      rw [k,k,alternating,alternating,equalCode h]

theorem onto (a : Signs) :
    total a origin origin = a ∧ alternating a origin origin = a := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> decide

end Seeker.Factor236

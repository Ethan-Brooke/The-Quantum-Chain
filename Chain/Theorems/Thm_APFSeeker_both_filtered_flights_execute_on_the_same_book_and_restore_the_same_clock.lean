/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_both_filtered_flights_execute_on_the_same_book_and_restore_the_same_clock
title: The same prepared state accepts both nine-tick histories and preserves every book entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: The same prepared state accepts both nine-tick histories and preserves every book entry. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_old_diagonal_writer_returns_the_two_home_history_to_a_single_occupied_entry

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

theorem fiveGo (x : Room) (h : x.1.1 fifthKey = true) :
    Executes step fifthWay (carry x again) (carry x (field true)) := by
  let v : St atTwo := ((x.1.1,move 5 again),x.2)
  have firstRun : Executes step firstFive (carry x again) v :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have hit : TwoWays.secondOpen false (move 5 again hub fifthPlace) := by
    unfold TwoWays.secondOpen
    left
    exact Or.inl (by decide +kernel)
  have one : runs (.grid _ (.mk (0,2) false fifthPlace false)) v := ⟨hub,hit⟩
  have q : Executes step fifthWay (carry x again) (updated x fifthKey (field true)) :=
    (executes_append step firstFive _ _ _).mpr ⟨v,firstRun,_,⟨one,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have k : Function.update x.1.1 fifthKey true = x.1.1 := by
    funext r
    by_cases a : r = fifthKey
    · rw [a,Function.update_self,h]
    exact Function.update_of_ne a ..
  unfold updated at q
  rw [k] at q
  exact q

theorem sixGo (x : Room) (h : x.1.1 (pairKey hub) = true) :
    Executes step (branch false) (carry x again) (carry x (field false)) := by
  let F := move 6 again
  have a : Executes step Coupling.motion (carry x again) (carry x F) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have k : gainPair false (F hub hub) ≠ zeroJ := by unfold F; decide +kernel
  have z := overwrite h k rfl
  exact (executes_append step Coupling.motion (.cons (writer hub) Coupling.three) _ _).mpr
    ⟨carry x F,a,carry x (madePairF hub false F),z,lastLap _⟩

theorem flight (b : Bool) : Executes step (branch b) ready (flank b) := by
  cases b
  · exact sixGo other paidH
  · exact fiveGo other paidP

theorem reads (b : Bool) : Executes step pairReads (flank b) (flank b) := by
  have a (p : V3) (h : src p) : Executes step (checkAt p) (flank b) (flank b) :=
    ⟨flank b,⟨fifthEntry p h,rfl⟩,rfl⟩
  exact (executes_append step _ _ _ _).mpr
    ⟨flank b,a site (Or.inl rfl),a north (Or.inr (Or.inl rfl))⟩

theorem before {s : Bool} (b : Bool) (e : Executes step Coupling.trial (launch s) s0) :
    Executes step (pre b) (launch s) (flank b) := by
  have g := (executes_append step _ _ _ _).mpr ⟨ready,initial e,flight b⟩
  exact (executes_append step _ _ _ _).mpr ⟨flank b,g,reads b⟩

theorem onAxis (b : Bool) :
    step gTwo afterOne (.grid _ (.tick2 (0,0))) (flank b) (meet b) := ⟨trivial,rfl⟩

end Seeker.Shared202

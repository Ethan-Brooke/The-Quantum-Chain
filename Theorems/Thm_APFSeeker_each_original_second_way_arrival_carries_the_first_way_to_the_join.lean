/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_each_original_second_way_arrival_carries_the_first_way_to_the_join
title: Both original arrivals carry the chosen first way and retain both paid home readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: Both original arrivals carry the chosen first way and retain both paid home readings. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_nine_tick_orders_make_and_read_the_same_entry_on_the_original_book
import Definitions.Def_APFSeeker_TheJointAtTheOriginalHomeAndItsTwoRelayMembers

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

theorem nextQuiet {F : JField} (h : quiet F) (k : Fin 3) : quiet (tickSecond k F) := by
  intro p q
  unfold quiet at h
  simp only [tickSecond,MarkGrid.tickField,h]
  rfl

theorem flightQuiet (n : ℕ) : quiet (move n again) := by
  induction n with
  | zero =>
    intro p q
    simp only [move,again,seed,onlyAtJ]
    split <;> rfl
  | succ n ih => exact nextQuiet ih _

theorem quietBranch (b : Bool) : quiet (field b) := by
  cases b
  · apply nextQuiet
    apply nextQuiet
    apply nextQuiet
    intro p q
    simp only [madePairF,onlyAtJ,gainPair,flightQuiet 6 hub hub]
    split <;> rfl
  · apply nextQuiet
    apply nextQuiet
    apply nextQuiet
    apply nextQuiet
    intro p q
    simp only [madeF,TwoWaysGrid.madeSecondF,TwoWays.gainSecond,flightQuiet 5 p fifthPlace]
    split <;> rfl

theorem factor (b : Bool) : field b = pairF beginOne (inbound b) := by
  funext p q
  by_cases h : p = hub
  · subst p
    apply Prod.ext
    · simp [pairF,beginOne,MarkGrid.onlyAt,TwoWays.pairOf,TwoWays.cmul,inbound]
    · rw [quietBranch b hub q]
      simp [pairF,beginOne,MarkGrid.onlyAt,TwoWays.pairOf,TwoWays.cmul,blank]
  · rw [outside h]
    simp [pairF,beginOne,MarkGrid.onlyAt,h,TwoWays.pairOf,TwoWays.cmul,zeroJ]

theorem stillPaid (p : V3) (h : src p) : book.1.1 (pairKey p) = true := by
  have ne : pairKey p ≠ key := by intro eq; nomatch eq
  change Function.update other.1.1 key true (pairKey p) = true
  rw [Function.update_of_ne ne]
  exact fifthEntry p h

theorem keepP : book.1.1 fifthKey = true := by
  have ne : fifthKey ≠ key := by decide
  change Function.update other.1.1 key true fifthKey = true
  rw [Function.update_of_ne ne]
  exact paidP

theorem paidReads (x : JField) :
    Executes step pairReads (carry book x) (carry book x) := by
  have a (p : V3) (h : src p) :
      Executes step (checkAt p) (carry book x) (carry book x) :=
    ⟨_,⟨stillPaid p h,rfl⟩,rfl⟩
  exact (executes_append step _ _ _ _).mpr
    ⟨_,a site (Or.inl rfl),a north (Or.inr (Or.inl rfl))⟩

theorem arrivals {s : Bool} (e b : Bool) (h : Executes step Coupling.trial (launch s) s0) :
    Executes step (beforeJoin e b) (launch s) (entry e b) := by
  have x := before b h
  unfold flank at x
  rw [factor b] at x
  have y := (executes_append step _ _ _ _).mpr ⟨_,x,runOffer e b⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,y,paidReads _⟩

end Seeker.Joint203

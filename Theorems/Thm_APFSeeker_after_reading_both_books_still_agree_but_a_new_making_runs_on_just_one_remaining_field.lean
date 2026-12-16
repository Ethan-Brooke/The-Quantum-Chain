/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_after_reading_both_books_still_agree_but_a_new_making_runs_on_just_one_remaining_field
title: A test of the field distinguishes the two different finishes left by reading the same book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: A test of the field distinguishes the two different finishes left by reading the same book. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_an_original_home_making_separates_the_two_arrivals_on_the_already_spent_addresses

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

theorem sideValues :
    right (field true) hub sideSpot = (⟨0,0,0,-64⟩,⟨0,0,0,0⟩) ∧
    right (field false) hub sideSpot = zeroJ := by decide +kernel

theorem sideGuard :
    Executes step ask (readEnd true) sideEnd ∧
    ∀ z, ¬ Executes step ask (readEnd false) z := by
  constructor
  · have g : TwoWays.secondOpen false (right (field true) hub sideSpot) := by
      rw [sideValues.1]
      unfold TwoWays.secondOpen
      left
      exact Or.inr (by decide)
    have bit : sideEnd.1.1 sideKey = true := by
      change Function.update other.1.1 sideKey true sideKey = true
      exact Function.update_self ..
    exact ⟨sideEnd,⟨⟨hub,g⟩,rfl⟩,sideEnd,⟨bit,rfl⟩,rfl⟩
  · rintro z ⟨_,⟨⟨p,m⟩,_⟩,_⟩
    have f : right (field false) p sideSpot = zeroJ := by
      by_cases h : p = hub
      · subst p; exact sideValues.2
      change tickSecond 0 (two (field false)) p sideSpot = _
      simp only [tickSecond,MarkGrid.tickField,away h]
      rfl
    change TwoWays.secondOpen false (right (field false) p sideSpot) at m
    rw [f] at m
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at m

theorem sideEntries (p : V3) (h : src p) : sideEnd.1.1 (pairKey p) = true := by
  have ne : pairKey p ≠ sideKey := by intro e; nomatch e
  change Function.update other.1.1 sideKey true (pairKey p) = true
  rw [Function.update_of_ne ne]
  exact fifthEntry p h

theorem secondUpdate (C : NNReal) (hr : Respects C) (p : V3) (h : src p)
    (z : Room) (r k : TiedGrid.Rc) (F G : JField)
    (e : ∀ v, src v →
      (updated (updated (ServingMotion.finish z) r F) k G).1.1 (pairKey v) = true) :
    servedAt C hr p (updated (updated (ServingMotion.finish z) r F) k G) := by
  exact (afterMake C hr p h (updated z r F) k G e).1

theorem sideTasks (C : NNReal) (hr : Respects C) (p : V3) (h : src p) :
    servedAt C hr p sideEnd := by
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  exact secondUpdate C hr p h z fifthKey sideKey extraField sideField sideEntries

end Seeker.Shared202

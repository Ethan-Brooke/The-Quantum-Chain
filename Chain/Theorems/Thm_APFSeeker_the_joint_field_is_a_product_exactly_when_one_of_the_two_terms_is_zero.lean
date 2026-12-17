/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_the_joint_field_is_a_product_exactly_when_one_of_the_two_terms_is_zero
title: The written joint and the returned field are products exactly when one incoming term vanishes on the specified slice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: The written joint and the returned field are products exactly when one incoming term vanishes on the specified slice. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_complete_receiver_test_is_a_consequence_of_the_signed_sum_law_on_the_original_histories

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

open APFPaper6.TwoWaysGrid (swapJ the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)

theorem productAt (u v : Num4) :
    onlyAtJ middle middle (TwoWays.pairOf u v) =
      pairF (MarkGrid.onlyAt middle u) (MarkGrid.onlyAt middle v) := by
  funext p q
  by_cases a : p = middle <;> by_cases b : q = middle <;>
    simp [onlyAtJ,MarkGrid.onlyAt,pairF,TwoWays.pairOf,TwoWays.cmul,zeroJ,a,b]

theorem oneInput (a b : ℤ) (h : a = 0 ∨ b = 0) :
    ∃ f g, onlyAtJ middle middle (atom 0 (-b) 0 (-a)) = pairF f g := by
  rcases h with rfl|rfl
  · have e : atom 0 (-b) 0 (-0) = TwoWays.pairOf ⟨1,0,0,0⟩ ⟨0,0,0,-b⟩ := by
      simp [atom,TwoWays.pairOf,TwoWays.cmul]
    rw [e,productAt]
    exact ⟨_,_,rfl⟩
  · have e : atom 0 (-0) 0 (-a) = TwoWays.pairOf ⟨0,0,1,0⟩ ⟨0,-a,0,0⟩ := by
      simp [atom,TwoWays.pairOf,TwoWays.cmul]
    rw [e,productAt]
    exact ⟨_,_,rfl⟩

theorem matched (a b : ℤ) :
    (∃ f g, onlyAtJ middle middle (atom 0 (-b) 0 (-a)) = pairF f g) ↔ a = 0 ∨ b = 0 := by
  refine ⟨?_,oneInput a b⟩
  rintro ⟨f,g,h⟩
  have e := pointMinor f g middle
  rw [← h] at e
  simpa [onlyAtJ,atom,mul_eq_zero,or_comm] using e

theorem crossReadings (a b : ℤ) :
    let G := sendBack (onlyAtJ middle middle (atom 0 (-b) 0 (-a)))
    let q : V3 := ⟨1,1,-1⟩
    G hub q = (⟨0,a-b,0,0⟩,Joint203.blank) ∧
    G q hub = (⟨0,b-a,0,0⟩,Joint203.blank) ∧
    G q q = (⟨a+b,0,0,0⟩,Joint203.blank) := by
  simp (config := {decide := true}) [sendBack,tickSecond,tickFirst,swapJ,
    MarkGrid.tickField,MarkWorld.relay,onlyAtJ,zeroJ,atom,Joint203.blank]
  ring_nf
  simp

theorem spatial (a b : ℤ) :
    (∃ f g, sendBack (onlyAtJ middle middle (atom 0 (-b) 0 (-a))) = pairF f g) ↔
      a = 0 ∨ b = 0 := by
  constructor
  · rintro ⟨f,g,h⟩
    have e := spatialMinor f g hub ⟨1,1,-1⟩
    obtain ⟨s,t,u⟩ := crossReadings a b
    rw [← h,sumLaw,s,t,u] at e
    change (a+b)*(a+b)-0*0-(0*0-(a-b)*(b-a)) = 0 at e
    have k : a*b = 0 := by linarith
    exact mul_eq_zero.mp k
  · intro h
    obtain ⟨f,g,e⟩ := oneInput a b h
    rw [e]
    unfold sendBack
    rw [the_rule_for_the_first_way_carries_a_pair_as_a_pair,
      the_rule_for_the_first_way_carries_a_pair_as_a_pair,
      the_rule_for_the_second_way_carries_a_pair_as_a_pair,
      the_rule_for_the_second_way_carries_a_pair_as_a_pair]
    exact ⟨_,_,rfl⟩

theorem productIff (F : JField) (a b : ℤ)
    (h : ∀ p, tickSecond 1 F p middle =
      onlyAtJ hub middle (⟨0,a,b,0⟩,Joint203.blank) p middle) :
    ((∃ f g, madePairF middle false (bring F) = pairF f g) ↔ a = 0 ∨ b = 0) ∧
    ((∃ f g, sendBack (madePairF middle false (bring F)) = pairF f g) ↔ a = 0 ∨ b = 0) := by
  rw [madePairF,fromColumn F a b h]
  exact ⟨matched a b,spatial a b⟩

end Seeker.Joint205

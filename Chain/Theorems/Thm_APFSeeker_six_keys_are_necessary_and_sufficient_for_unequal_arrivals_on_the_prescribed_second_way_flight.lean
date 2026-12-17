/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_six_keys_are_necessary_and_sufficient_for_unequal_arrivals_on_the_prescribed_second_way_flight
title: The departure from the shared turn after the original diagonal cut requires and attains a sixth address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: The departure from the shared turn after the original diagonal cut requires and attains a sixth address. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_filtered_routes_preserve_the_complete_held_tasks_at_all_three_homes
import Theorems.Thm_APFSeeker_each_chosen_filter_adds_one_fresh_address_to_the_shared_five

set_option autoImplicit false

namespace Seeker.Flanks201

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
open Seeker.Clock200

theorem start : track 0 0 s3.1.2 := by
  rw [field3]
  exact ⟨0,le_rfl,rfl,-8,0,0,0,rfl⟩

theorem minimumCost {z : Room} (w : Word Fr gTwo gTwo) (go : Executes step w s3 z)
    (nf : noFirst w) (time : ticks w ≤ 9) (bad : ¬ linked z.1.2) :
    6 ≤ calibration gTwo (charge (path.append w)) := by
  have ns : ¬ charge w ⊆ fiveKeys := fun sub => bad (five w go nf time sub start)
  have small : fiveKeys ⊂ fiveKeys ∪ charge w :=
    ⟨Finset.subset_union_left,fun h => ns (Finset.subset_union_right.trans h)⟩
  have k := Finset.card_lt_card small
  have p : fiveKeys.card = 5 := by
    have a := price
    change (fiveKeys.card : NNReal) = 5 at a
    exact_mod_cast a
  rw [charge_append,pathPrice]
  change (6 : NNReal) ≤ ((fiveKeys ∪ charge w).card : NNReal)
  have h : 6 ≤ (fiveKeys ∪ charge w).card := by omega
  exact_mod_cast h

theorem tight (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    (∃ (w : Word Fr gTwo gTwo) (z : Room),
      noFirst w ∧ ticks w ≤ 9 ∧ Executes step w s3 z ∧ ¬ linked z.1.2 ∧
      InClass C gTwo (launch b) ⟨gTwo,path.append w⟩) ↔ 6 ≤ cap C gTwo := by
  constructor
  · rintro ⟨w,z,nf,t,e,f,h⟩
    exact le_trans (minimumCost w e nf t f) h.2
  · intro budget
    obtain ⟨_,c,_⟩ := exactOriginal C hc hr b
    have r := actual true false
    obtain ⟨nf,t⟩ := nineTicks true false
    refine ⟨route true false,waiting true false,nf,t.le,r,?_,⟨waiting true false,?_⟩,?_⟩
    · exact fun h => Bool.noConfusion ((breaksTie true false).mp h)
    · exact (executes_append step _ _ _ _).mpr ⟨s3,pathRuns c.1,r⟩
    · change calibration gTwo (charge (path.append (route true false))) ≤ _
      rwa [routePrice,sixPrice]

end Seeker.Flanks201

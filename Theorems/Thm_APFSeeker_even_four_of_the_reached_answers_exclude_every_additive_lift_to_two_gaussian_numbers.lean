/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_even_four_of_the_reached_answers_exclude_every_additive_lift_to_two_gaussian_numbers
title: No additive map to a pair of Gaussian numbers gives these four answers even up to independent phases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: No additive map to a pair of Gaussian numbers gives these four answers even up to independent phases. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_three_units_cannot_balance_after_the_first_joint_answer_goes_to_zero
import Theorems.Thm_APFSeeker_the_four_tested_tallies_form_a_parallelogram_on_the_original_family

set_option autoImplicit false

namespace Seeker.Persistence307
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)

theorem obstruct (f : D → Vec 2)
    (matchFour : ∀ y, JtSum [f y] = targetJoint a y)
    (balance : f a + f c = f b + f d) : False := by
  have first (y : D) : ∃ u : GaussianIntˣ,
      f y 0 = (u : GaussianInt) * sum97 (target a y).1 (target a y).2 0 := by
    obtain ⟨u,h⟩ := (jtSum_eq_iff _ _).mp (matchFour y)
    rw [Groups097.total97,List.sum_singleton] at h
    exact ⟨u,congrFun h.symm 0⟩
  obtain ⟨u,hu⟩ := first a
  obtain ⟨v,hv⟩ := first b
  obtain ⟨w,hw⟩ := first c
  obtain ⟨t,ht⟩ := first d
  obtain ⟨ea,eb,ec,ed⟩ := targetValues
  have h := congrFun balance 0
  simp only [Pi.add_apply,hu,hv,hw,ht,ea,eb,ec,ed,mul_zero,zero_add,← add_mul] at h
  exact threeUnits w v t (mul_right_cancel₀ (by norm_num : (-2 : GaussianInt) ≠ 0) h)

theorem noAdditive (L : (WayN 2 → ℤ) → Vec 2)
    (add : ∀ t s, L (t+s) = L t + L s) :
    ¬ ∀ y, JtSum [L (source a y)] = targetJoint a y := by
  intro matchFour
  apply obstruct (fun y => L (source a y)) matchFour
  rw [←add,←add,equalTotals]

theorem noCounts (L : (WayN 2 → ℤ) → (WayN 2 → ℤ))
    (add : ∀ t s, L (t+s) = L t + L s) :
    ¬ ∀ y, JtSum [numN (L (source a y))] = targetJoint a y := by
  apply noAdditive (fun t => numN (L t))
  intro t s
  rw [add]
  funext i
  simp only [numN,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

end Seeker.Persistence307

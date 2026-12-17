/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_two_readings_of_one_tick_turn_only_the_second_of_two_tested_entries
title: At one place the same nonzero reference accompanies a clockwise quarter difference, then one guard vanishes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: At one place the same nonzero reference accompanies a clockwise quarter difference, then one guard vanishes. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneTubeAndTwoReadingsOfTheFirstTick
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt

set_option autoImplicit false

namespace Seeker.Tube226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)
open Seeker.Trial142 (clock tick)
open APFPaper6.TwoWays (Joint2 firstOpen gainFirst)
open Seeker.Native142 (slice)

open APFSib.Place (toC)
open scoped ComplexConjugate

theorem canStart (a : Bool) :
    firstOpen a (Native142.value tubeFormLinks 1 (loc a)) := by
  cases a <;> simp only [firstOpen] <;> decide +kernel

theorem meeting (a : Bool) : flow 1 (chosen a) 5 focus =
    if a then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩) := by
  cases a <;> decide +kernel

theorem atRead (a : Bool) : flow 1 (chosen a) 6 pickup =
    if a then (⟨0,0,0,0⟩,⟨4,-4,4,4⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩) := by
  cases a <;> decide +kernel

theorem complexPair (a : Bool) :
    toC (flow 1 (chosen a) 5 focus) (0,0) = 4 ∧
    toC (flow 1 (chosen a) 5 focus) (1,0) = (if a then 4 else -4 * Complex.I) := by
  rw [meeting]
  cases a <;> constructor <;> apply Complex.ext <;> norm_num [toC,APFSib.Place.cpart]

theorem noCommonLaw (J : Bool → Joint2)
    (h : ∀ a, J a = flow 1 (chosen a) 5 focus) :
    ¬ ∃ (c : Bool → ℂ) (s : Fin 2 → ℂ), ∀ a i,
      conj (toC (J a) (i,0)) = c a * s i * toC (J a) (i,0) := by
  rintro ⟨c,s,e⟩
  have four : conj (4:ℂ) = 4 := by apply Complex.ext <;> norm_num
  have ref (a : Bool) : c a * s 0 = 1 := by
    have u := e a 0
    rw [h,(complexPair a).1] at u
    apply mul_right_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
    rw [one_mul,← u,four]
  have eq : c true = c false := by
    have live : s 0 ≠ 0 := by intro v; have z := ref true; rw [v,mul_zero] at z; exact zero_ne_one z
    exact mul_right_cancel₀ live ((ref true).trans (ref false).symm)
  have pos := e true 1
  have neg := e false 1
  rw [h,(complexPair true).2,eq] at pos
  have u : c false * s 1 = 1 := by
    apply mul_right_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
    rw [one_mul]
    norm_num at pos
    rw [four] at pos
    exact pos.symm
  rw [h,(complexPair false).2,u] at neg
  norm_num at neg
  have v := congrArg Complex.im neg
  norm_num at v

end Seeker.Tube226

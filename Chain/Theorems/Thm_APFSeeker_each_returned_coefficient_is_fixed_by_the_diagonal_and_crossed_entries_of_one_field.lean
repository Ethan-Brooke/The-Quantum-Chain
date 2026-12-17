/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_each_returned_coefficient_is_fixed_by_the_diagonal_and_crossed_entries_of_one_field
title: The four actual entries determine the two coefficients separately for arbitrary signed integer inputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: The four actual entries determine the two coefficients separately for arbitrary signed integer inputs. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ACommonKnockAtTheSevenAddressArrivalAndTheFourEntryReadingOfItsReturn

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem readBack (a b : ℤ) :
    square (sendBack (onlyAtJ middle middle (atom 0 (-b) 0 (-a)))) =
      answer (-(a : ℂ)) b := by
  obtain ⟨h,k,l⟩ := crossReadings a b
  rw [square,oppositeSite,sumLaw,h,k,l]
  funext j
  rcases j with j|j <;> fin_cases j <;> simp [split,answer] <;> ring

theorem separate {u v r t : ℂ} :
    answer u v = answer r t ↔ u = r ∧ v = t := by
  constructor
  · intro e
    have h : v-u = t-r := congrFun e (.inl 0)
    have k : Complex.I*(u+v) = Complex.I*(r+t) := congrFun e (.inr 1)
    have l := mul_left_cancel₀ Complex.I_ne_zero k
    constructor
    · linear_combination (l-h)/2
    · linear_combination (l+h)/2
  · rintro ⟨rfl,rfl⟩
    rfl

theorem uniqueArrival (b : Option Bool) (c d : ℂ) :
    square (finishAt (near b)).1.2 = answer c d ↔
    c = -((fromO (wave b)).1.2 : ℂ) ∧ d = ((fromN (wave b)).1.1 : ℂ) := by
  have e : square (returned (near b)) = answer 64 (near b) := by
    simpa [returned,kept,stripe] using readBack (-64) (near b)
  change square (returned _) = _ ↔ _
  rw [e,separate,(fixedLeft b).1,(fixedLeft b).2.1]
  simp [eq_comm]

end Seeker.Mass207

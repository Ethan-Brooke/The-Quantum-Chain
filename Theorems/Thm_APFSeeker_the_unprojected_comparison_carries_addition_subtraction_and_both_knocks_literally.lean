/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_unprojected_comparison_carries_addition_subtraction_and_both_knocks_literally
title: The coordinate comparison preserves both port operations and takes the actual double knock to an involution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master f40a662.
statement: The coordinate comparison preserves both port operations and takes the actual double knock to an involution. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheCoordinateComparisonOfTheRawPairWithTheTwoWayPhaseTest

set_option autoImplicit false

namespace Seeker.Compare317

open APFSib.JointSheets APFSib.SumsOfPairs APFSib.NativeTests
open Seeker.Test231 Seeker.Meet317 Seeker.Sheet222
open Seeker.Dispatch (Room)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
noncomputable section

theorem homogeneous (k : ℂ) (u : J → ℂ) : action (k • u) = k • action u := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [action]

theorem turn (A : JointM) : action (vector A) = vector (twice A) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [action,vector,twice,knockFirst,knockSecond,neg_div]

theorem involution (u : J → ℂ) : action (action u) = u := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [action]

theorem sums (A B : JointM) :
    vector A + vector B = vector (A+B) ∧ vector A - vector B = vector (A-B) := by
  constructor <;> funext p <;> simp [vector,add_div,sub_div]
end

end Seeker.Compare317

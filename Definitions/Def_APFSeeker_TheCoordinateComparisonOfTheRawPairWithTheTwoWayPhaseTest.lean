/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_TheCoordinateComparisonOfTheRawPairWithTheTwoWayPhaseTest
title: A mathematical comparison maps each of the four signed entries to one coordinate with a common scale
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master f40a662.
statement: A mathematical comparison maps each of the four signed entries to one coordinate with a common scale. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_sum_and_difference_split_the_raw_squared_size_equally_after_the_relative_turn
import Definitions.Def_APFSib_AJointOnTwoWaysSplitWithOneKnockATurnOnWayOneAndATestOfTheWays

set_option autoImplicit false

namespace Seeker.Compare317

open APFSib.JointSheets APFSib.SumsOfPairs APFSib.NativeTests
open Seeker.Test231 Seeker.Meet317 Seeker.Sheet222
open Seeker.Dispatch (Room)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
noncomputable section

/-- Compare the four integer entries in their literal order, without a product
map. This is a test encoding. It supplies no extra physical ring or flight. -/
def vector (A : JointM) (p : J) : ℂ := (A p.1 p.2 : ℂ) / 2

def action (u : J → ℂ) (p : J) : ℂ :=
  if p.1 = 0 then
    if p.2 = 0 then u (1,1) else -u (1,0)
  else
    if p.2 = 0 then -u (0,1) else u (0,0)
end

end Seeker.Compare317

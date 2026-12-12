/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_ASelectedOriginalCornerAndItsIntegerWeight
title: The two signed integer coordinates and squared weight of a selected original joint corner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 and the original joint field and two-place context definitions.
status: The side choice of each local way fixes one Gaussian corner.
statement: Read its two integer coordinates and the squared weight on precisely that output.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt

set_option autoImplicit false
open APFPaper6

namespace Seeker.Corner126

def coords (J : TwoWays.Joint2) (a b : Bool) : ℤ × ℤ :=
  let row := if a then J.1 else J.2
  if b then (row.r,row.x) else (row.y,row.z)

def score (J : TwoWays.Joint2) (a b : Bool) : ℤ :=
  (coords J a b).1 ^ 2 + (coords J a b).2 ^ 2

end Seeker.Corner126

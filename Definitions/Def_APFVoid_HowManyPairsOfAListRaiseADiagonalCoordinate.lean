/-
name: APFVoid_HowManyPairsOfAListRaiseADiagonalCoordinate
title: How many pairs of a list raise a diagonal coordinate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original joint can keep of finite sums, Closet c1c7d4b32, void/joint-finish-316-363, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 upCount: how many pairs of a list have that coordinate 2.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_FourSignPairsTheListOfNPairsAtEachPairOfNumbersAndTheTwoDiagonalCoordinatesOfATotal
import Theorems.Thm_APFVoid_lists_of_n_held_sign_pairs_reach_at_least_n_plus_one_squared_different_product_totals

set_option autoImplicit false

namespace Astra.JointTotals316

open Astra.ExchangeMates316 Astra.ExchangeMates316.Families

def upCount (d : Bool) (l : Pairs) : ℕ := l.countP (fun t => decide (atOne d t=2))

end Astra.JointTotals316

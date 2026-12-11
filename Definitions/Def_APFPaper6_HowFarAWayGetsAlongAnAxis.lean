/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_HowFarAWayGetsAlongAnAxis
title: How far along an axis a way gets whose records are along given axes with given signs, and the number of records along an axis
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:01 HST, to this seat's question "Does a wave move at the same rate
 along each of the three axes?": "yes". A ruling, recorded in
 RULING_a_wave_moves_at_the_same_rate_along_each_of_the_three_axes_2026-11-20. SUPPLIED by this seat:
 both definitions. The three axes are the three members of Fin 3; a record is an axis and a sign,
 plus for true.
consumes_inputs: none.
statement: reachAlong a l is the sum, over the records of the list l that are along the axis a, of
 plus one for a record with sign plus and minus one for a record with sign minus. recordsAlong a l
 is the number of records of the list l that are along the axis a, as a whole number.
not_claimed: that a way may take any sign at any record: under the rule on file a way goes straight
 on where two records along one axis follow each other. The definitions count hops and nothing else.
-/
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- How far along the axis `a` a way gets, in hops, whose records are those of the list. -/
def reachAlong (a : Fin 3) : List (Fin 3 × Bool) → ℤ
  | [] => 0
  | r :: rs => (if r.1 = a then (if r.2 then 1 else -1) else 0) + reachAlong a rs

/-- The number of records of the list that are along the axis `a`. -/
def recordsAlong (a : Fin 3) : List (Fin 3 × Bool) → ℤ
  | [] => 0
  | r :: rs => (if r.1 = a then 1 else 0) + recordsAlong a rs

end APFPaper6.TurnRule3

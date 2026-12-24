/-
name: APFSEO_TheTwoMovesOfTwoRingsOnTheirFourRealNumbers
title: The two moves of two rings on their four real numbers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Axis, Coeff, Table, knockR, invertR, Preserves, basis, p, q, r1, t. A table is kept by a move if every pair scores as before.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Definitions.Def_APFSEO_TwoHeldRingsReadByHalfTheirSumAndHalfTheirDifference
import Definitions.Def_APFPaper5_K1_MarkTable
import Definitions.Def_APFSib_K1OnRecordsOnNRingsTheCoordinateEachOutputReadsTheUnitNumberOfAnOutputAndK1sTableOnRecordsReadOnTwoNumbersThroughTheirOutputs
import Theorems.Thm_APFSEO_On_two_rings_read_by_sum_and_difference_the_second_rings_quarter_turn_is_a_half_step_of_the_exchange_though_no_hold_taken_twice_exchanges_the_two_phases_themselves
import Theorems.Thm_APFSib_K1_on_records_on_n_rings_K1s_table_on_records_reads_the_score_exactly_when_no_record_has_two_outputs_and_each_has_equally_many_and_never_reads_the_knock

set_option autoImplicit false

namespace TwoRingStudy

open APFPaper5.K1 APFSib.K1OnRecords APFSib.MobiusOccupant.ContextHoldReach Complex

abbrev Axis := Fin 2 × Bool

abbrev Coeff := Axis → ℝ

abbrev Table := Axis → Axis → ℝ

/-- On the four real coordinates of the two phases. -/
def knockR (x : Coeff) : Coeff := fun a =>
  if a.1 = 0 then x a else if a.2 then x (1,false) else -x (1,true)

def invertR (x : Coeff) : Coeff := fun a => -x (Equiv.swap 0 1 a.1,a.2)

def Preserves (G : Table) (M : Coeff → Coeff) : Prop :=
  ∀ x y, tableForm G (M x) (M y) = tableForm G x y

def basis (a : Axis) : Coeff := fun b => if b = a then 1 else 0

abbrev p : Axis := (0,false)

abbrev q : Axis := (0,true)

abbrev r1 : Axis := (1,false)

abbrev t : Axis := (1,true)

end TwoRingStudy

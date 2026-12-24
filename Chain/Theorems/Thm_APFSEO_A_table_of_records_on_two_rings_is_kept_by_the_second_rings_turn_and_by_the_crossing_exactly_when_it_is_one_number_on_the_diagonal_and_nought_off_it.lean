/-
name: APFSEO_A_table_of_records_on_two_rings_is_kept_by_the_second_rings_turn_and_by_the_crossing_exactly_when_it_is_one_number_on_the_diagonal_and_nought_off_it
title: A table of records on two rings is kept by the second rings turn and by the crossing exactly when it is one number on the diagonal and nought off it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. knockR_actual, invertR_actual: the two moves on the four real numbers that the outputs read.
 2. both_preserve_iff, actual_record_table: the criterion, for any table that reads alike both ways, and for a table read off weighted records.
note: The definitions that the source file quotes from the tree are taken from the tree. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoMovesOfTwoRingsOnTheirFourRealNumbers
import Theorems.Thm_APFSEO_On_two_rings_read_by_sum_and_difference_the_second_rings_quarter_turn_is_a_half_step_of_the_exchange_though_no_hold_taken_twice_exchanges_the_two_phases_themselves
import Theorems.Thm_APFSib_K1_on_records_on_n_rings_K1s_table_on_records_reads_the_score_exactly_when_no_record_has_two_outputs_and_each_has_equally_many_and_never_reads_the_knock
import Definitions.Def_APFSEO_TwoHeldRingsReadByHalfTheirSumAndHalfTheirDifference
import Definitions.Def_APFPaper5_K1_MarkTable
import Definitions.Def_APFSib_K1OnRecordsOnNRingsTheCoordinateEachOutputReadsTheUnitNumberOfAnOutputAndK1sTableOnRecordsReadOnTwoNumbersThroughTheirOutputs

set_option autoImplicit false

namespace TwoRingStudy

open APFPaper5.K1 APFSib.K1OnRecords APFSib.MobiusOccupant.ContextHoldReach Complex

theorem knockR_actual (o : Raw) :
    outCoord (phases (second o)) = knockR (outCoord (phases o)) := by
  have e := second_on_phases o
  have e0 : phases (second o) 0 = phases o 0 := congrArg Prod.fst e
  have e1 : phases (second o) 1 = I * phases o 1 := congrArg Prod.snd e
  funext ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [outCoord,knockR,e0,e1]

theorem invertR_actual (o : Raw) :
    outCoord (phases (invert o)) = invertR (outCoord (phases o)) := by
  have e := invert_on_phases o
  have e0 : phases (invert o) 0 = - phases o 1 := congrArg Prod.fst e
  have e1 : phases (invert o) 1 = - phases o 0 := congrArg Prod.snd e
  funext ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [outCoord,invertR,e0,e1]

private theorem single (G : Table) (a b : Axis) :
    tableForm G (basis a) (basis b) = G a b := tableForm_single G a b

private theorem negRight (G : Table) (x y : Coeff) :
    tableForm G x (-y) = -tableForm G x y := by
  simp [tableForm,Finset.sum_neg_distrib]

private theorem negBoth (G : Table) (x y : Coeff) :
    tableForm G (-x) (-y) = tableForm G x y := by simp [tableForm]

private theorem acts :
    knockR (basis p) = basis p ∧ knockR (basis q) = basis q ∧
    knockR (basis r1) = basis t ∧ knockR (basis t) = -basis r1 ∧
    invertR (basis p) = -basis r1 ∧ invertR (basis q) = -basis t := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> funext ⟨i,b⟩ <;> fin_cases i <;> cases b <;>
    norm_num [knockR,invertR,basis,p,q,r1,t]

/-- Exact criterion on the complete real coefficient table, with symmetry.
    Testing only a subset of accessible vectors is a different hypothesis. -/
theorem both_preserve_iff (G : Table) (symm : ∀ i j, G i j = G j i) :
    Preserves G knockR ∧ Preserves G invertR ↔
    ∃ c : ℝ, ∀ i j, G i j = if i = j then c else 0 := by
  constructor
  · rintro ⟨K,D⟩
    obtain ⟨kp,kq,kr,kt,dp,dq⟩ := acts
    have a := K (basis p) (basis r1)
    have b := K (basis p) (basis t)
    have c := K (basis q) (basis r1)
    have d := K (basis q) (basis t)
    have e := K (basis r1) (basis t)
    have f := K (basis r1) (basis r1)
    have g := D (basis p) (basis p)
    have h := D (basis q) (basis q)
    have j := D (basis p) (basis q)
    simp only [dp,dq,negBoth,single] at g h j
    simp only [kp,kq,kr,kt,negRight,single] at a b c d e f
    have spq := symm p q
    have spr := symm p r1
    have spt := symm p t
    have sqr := symm q r1
    have sqt := symm q t
    have srt := symm r1 t
    refine ⟨G p p, ?_⟩
    rintro ⟨i,x⟩ ⟨k,y⟩
    fin_cases i <;> fin_cases k <;> cases x <;> cases y <;>
      simp [p] <;> linarith!
  · rintro ⟨c,h⟩
    have eq : G = (fun a b => if a = b then c else 0) := funext fun a => funext (h a)
    rw [eq]
    constructor <;> intro x y <;> rw [tableForm_diag,tableForm_diag] <;>
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,knockR,invertR] <;> ring_nf <;> simp

theorem actual_record_table {W : Type*} [Fintype W] (w : W → ℝ)
    (mark : Axis → W → Bool) :
    Preserves (atomTable w mark) knockR ∧ Preserves (atomTable w mark) invertR ↔
    ∃ c : ℝ, ∀ i j, atomTable w mark i j = if i = j then c else 0 := by
  apply both_preserve_iff
  intro i j
  unfold atomTable
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm (ind (mark i a))]

end TwoRingStudy

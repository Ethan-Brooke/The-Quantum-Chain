/-
name: APFAuditor_a_count_that_is_the_number_of_rings_times_the_size_adds_over_the_rings_at_each_width_and_is_not_the_sum_of_the_parts_counted_alone
title: A count that is the number of rings times the size adds over the rings at each width, and is not the sum of the parts counted alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 twoClaims: the number of rings times a family's size keeps the condition on processes and gives nought for no ways. At each width it is the sum over the rings of one rule. On two rings it is not the sum of
 what each part counts on one ring.
note: So the condition `look` of row 4425 holds two claims: that the parts add, and that a part counts the same at every width. Neither is asked by the five lines of row 4431. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AUnitThatDependsOnTheNumberOfRings
import Theorems.Thm_APFSib_a_count_of_ways_that_no_process_without_a_record_changes_and_whose_parts_over_the_rings_come_to_the_whole_is_the_size_of_their_number_but_for_a_unit
import Definitions.Def_APFSib_WhatIsAskedOfACountOfWaysAndTheSizeOfAFamily

set_option autoImplicit false

namespace APFAuditor.Look296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j n : ℕ}

theorem twoClaims :
    (∀ n (L : ℕ) (S : Branch n) (F G : List (Outs n)), 1 ≤ L → (does L S)ᴴ * does L S = 1 →
      does L S *ᵥ famNum F = famNum G → counted n F = counted n G) ∧
    (∀ n, counted n [] = 0) ∧
    (∀ n (F : List (Outs n)), counted n F = ∑ r, part n (onRing r F)) ∧
    (∃ F : List (Outs 2), counted 2 F ≠ ∑ r, counted 1 (onRing r F)) := by
  refine ⟨fun n L S F G hL hU eq => congrArg ((n : ℝ) * ·) (the_size_counts.keeps n L S F G hL hU eq),
    fun n => ?_,fun n F => ?_,?_⟩
  · simp [counted,sizeOf_rings,famNum]
  · unfold counted part
    rw [the_size_counts.look n F, Finset.mul_sum]
  · refine ⟨[fun _ => false],?_⟩
    norm_num [counted, sizeOf_rings, onRing_num, Fin.sum_univ_succ, famNum,phases,ph,onRing,Complex.normSq_apply]

end APFAuditor.Look296

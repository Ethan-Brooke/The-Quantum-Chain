/-
name: APFVoid_After_shortening_two_families_agree_on_every_paid_continuation_of_each_first_comparison_and_each_later_permitted_one_exactly_when_the_oriented_counts_agree_at_each_output
title: After shortening two families agree on every paid continuation of each first comparison and each later permitted one exactly when the oriented counts agree at each output
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 immediate, singleton, each, exactNumber, exactCounts.
note: That every record of a merged family must be taken at these ends is not had from any source. The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheHistoryOfTestedEndsAndAllTheComparisonsOnTheShortenedHistories
import Theorems.Thm_APFVoid_The_table_that_096_reads_off_the_tested_ends_of_families_is_side_by_side_in_the_tests_and_in_the_preparations_and_with_correct_tests_it_is_the_sum_of_the_separate_bills
import Theorems.Thm_APFVoid_A_planned_history_shortened_by_skipping_vacant_visits_and_dropping_opposite_neighbours_is_the_shortest_with_its_reading_and_such_histories_are_told_apart_by_nothing_else
import Definitions.Def_APFVoid_TheTableThat096ReadsOffTheEndsOfTestsOnPreparations
import Definitions.Def_APFVoid_AListOfPlannedVisitsShortenedByItsNeighboursAlone

set_option autoImplicit false

noncomputable section

namespace Astra.Scope050

open APFPaper1.Continuation APFOne

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open Lone096 (Tap Tape cell done play val)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open Reading048 (sync signed cancellation)

open ReturnPass096 (blank)

open EmissionMultiplicity (source W)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open JointReading096 (finalRoom)

open LiveRounds096 (three four)

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open Pair050 (line row width join)

variable {n : ℕ}

open Reduce050 (trim exactProfile)

open KOne050 (table)

variable (eps : ℝ) (T : Outs n → List (Hold n))

theorem immediate (he : 0<eps) (E P Q : List (Outs n)) :
    (∀ C, point C (done (trim (onPair T E P)))=point C (done (trim (onPair T E Q)))) ↔
    table eps T E P=table eps T E Q := by
  rw [exactProfile]
  change val (onPair T E P)=val (onPair T E Q) ↔
    eps * (val (onPair T E P) : ℝ)=eps * (val (onPair T E Q) : ℝ)
  constructor
  · intro h
    rw [h]
  · intro h
    exact_mod_cast mul_left_cancel₀ he.ne' h

theorem singleton (he : 0<eps) (hT : ∀ o, Tests (T o) o) (P Q : List (Outs n)) :
    (∀ o, table eps T [o] P=table eps T [o] Q) ↔ famNum P=famNum Q := by
  have h := (K1_on_merged_families (id : Outs n → Outs n) (fun v => ⟨v,rfl⟩)
    eps he T hT).2.2.2.2 P Q
  rw [← same_counts_iff_same_number]
  simpa only [KOne050.table,Bill050.linked,mergedOn,List.map_id] using h

theorem each (he : 0<eps) (hT : ∀ o, Tests (T o) o) (P Q : List (Outs n)) :
    (∀ E, table eps T E P=table eps T E Q) ↔ famNum P=famNum Q := by
  rw [← singleton eps T he hT]
  refine ⟨fun h o => h [o],fun h E => ?_⟩
  induction E with
  | nil => simp [KOne050.table,ends]
  | cons o E ih =>
    rw [show o::E=[o]++E from rfl,(KOne050.adds eps T).tests,(KOne050.adds eps T).tests,h,ih]

theorem exactNumber (hT : ∀ o, Tests (T o) o) (P Q : List (Outs n)) :
    looks T P Q ↔ famNum P=famNum Q := by
  have he : (0 : ℝ)<1 := by norm_num
  constructor
  · exact fun h => (each 1 T he hT P Q).mp (fun E => (immediate 1 T he E P Q).mp (h.1 E))
  · intro h
    refine ⟨fun E => (immediate 1 T he E P Q).mpr ((each 1 T he hT P Q).mpr h E),
      (Reduce050.every 1 he T P Q).mp ?_⟩
    exact (they_are_enough 1 T hT _ _).mpr (fixed_by_the_number 1 T hT _ _ h)

theorem exactCounts (hT : ∀ o, Tests (T o) o) (P Q : List (Outs n)) :
    looks T P Q ↔ ∀ i, oriented P i=oriented Q i :=
  (exactNumber T hT P Q).trans (same_counts_iff_same_number _ _).symm

end Astra.Scope050

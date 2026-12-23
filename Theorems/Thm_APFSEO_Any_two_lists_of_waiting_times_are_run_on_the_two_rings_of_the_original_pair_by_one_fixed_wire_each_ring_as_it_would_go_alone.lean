/-
name: APFSEO_Any_two_lists_of_waiting_times_are_run_on_the_two_rings_of_the_original_pair_by_one_fixed_wire_each_ring_as_it_would_go_alone
title: Any two lists of waiting times are run on the two rings of the original pair by one fixed wire, each ring as it would go alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. idle_reads, feedback_reads, refresh_reads, rounds_read, segment_reads, program_reads: each part of the wire.
 2. both_read, guarded_reads: the two lists side by side, also as a wire that asks the two listed cells first.
 3. raw_bank, held_tracks: the outputs of the two rings.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireForEachListOfWaitingTimesOnEachOfTwoRings
import Theorems.Thm_APFSEO_With_the_input_crossed_again_before_the_ring_has_settled_two_timings_of_eleven_crossings_and_twenty_nine_rounds_end_one_quarter_turn_on_and_one_quarter_turn_back
import Theorems.Thm_APFSEO_From_one_and_the_same_paid_service_all_sixteen_patterns_of_the_two_rings_outputs_can_be_reached_by_free_words_with_the_whole_task_and_its_bill_kept
import Definitions.Def_APFSEO_ARingCrossedAfterGivenNumbersOfRoundsAndTheFirstTimeItIsSettledAgain
import Definitions.Def_APFSEO_OutputsThatCanBeReachedAfterAPaidServiceByAFreeWord

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFMark.Inside (firstOf secondOf readsCell feedBack thenWire runWire
  firstRingWire firstCellIn secondRingWire secondCellIn)

open APFMark.Wired (one_wire_after_another_is_a_wire)

open WireCheck (Mem G Wire2 raw tracks)

open RawRotation ReentryStudy

theorem idle_reads (z : Mem) (i : Fin 2) : bank (runWire G.dims idle z) i = bank z i := by
  fin_cases i <;> apply Prod.ext <;> first | rfl | (funext k; fin_cases k <;> rfl)

theorem feedback_reads (z : Mem) (i j : Fin 2) :
    bank (runWire G.dims (feedbackAt i) z) j =
      if i = j then (!(bank z j).1,(bank z j).2) else bank z j := by
  fin_cases i <;> fin_cases j <;> apply Prod.ext <;>
    first | rfl | (funext k; fin_cases k <;> rfl)

theorem refresh_reads (z : Mem) (i j : Fin 2) :
    bank (runWire G.dims (refreshAt i) z) j =
      if i = j then ((bank z j).1,eightStep (bank z j).1 (bank z j).2) else bank z j := by
  fin_cases i <;> fin_cases j <;> apply Prod.ext <;>
    first | rfl | (funext k; fin_cases k <;> rfl)

theorem rounds_read (z : Mem) (i j : Fin 2) (n : ℕ) :
    bank (runWire G.dims (rounds i n) z) j =
      if i = j then ((bank z j).1,settle eightStep (bank z j).1 n (bank z j).2) else bank z j := by
  induction n with
  | zero => rw [rounds,idle_reads]; split <;> rfl
  | succ n ih =>
    rw [rounds,one_wire_after_another_is_a_wire,refresh_reads,ih]
    split <;> rfl

theorem segment_reads (z : Mem) (i j : Fin 2) (h : ℕ) :
    bank (runWire G.dims (segment i h) z) j =
      if i = j then pulse h (bank z j) else bank z j := by
  rw [segment,one_wire_after_another_is_a_wire,rounds_read,feedback_reads]
  split <;> rfl

theorem program_reads (z : Mem) (i j : Fin 2) (ds : List ℕ) :
    bank (runWire G.dims (programAt i ds) z) j =
      if i = j then follow (bank z j) ds else bank z j := by
  induction ds generalizing z with
  | nil => rw [programAt,idle_reads]; split <;> rfl
  | cons h ds ih =>
    rw [programAt,one_wire_after_another_is_a_wire,ih,segment_reads]
    split <;> rfl

theorem both_read (z : Mem) (d e : List ℕ) :
    bank (runWire G.dims (parallelRead d e) z) 0 = follow (bank z 0) d ∧
    bank (runWire G.dims (parallelRead d e) z) 1 = follow (bank z 1) e := by
  rw [parallelRead,one_wire_after_another_is_a_wire]
  constructor <;> rw [program_reads,program_reads] <;> rfl

theorem guarded_reads (z : Mem) (f : Wire2) (h : lit z = true) (i : Fin 2) :
    bank (runWire G.dims (gate f) z) i = bank (runWire G.dims f z) i := by
  have e (j : Fin (G.dims.2+1)) :
      value ((runWire G.dims (gate f) z).2 j) = value ((runWire G.dims f z).2 j) := by
    rw [gate_values,h]
    rfl
  fin_cases i <;> apply Prod.ext
  · exact e 0
  · exact funext fun _ => e _
  · exact e 9
  · exact funext fun _ => e _

theorem raw_bank (z : Mem) (i : Fin 2) (t : Bool) :
    raw z (i,t) = (bank z i).2 (if t then 7 else 3) := by
  fin_cases i <;> cases t <;> rfl

theorem held_tracks (z : Mem) (a : held (bank z 0)) (b : held (bank z 1)) :
    tracks z (raw z) := by
  let r := APFBuilder.OccupantRebuilt.ringsOf z a b
  have t : tracks z (APFBuilder.OccupantRebuilt.ofMarks.outs 1 r) := ⟨r,⟨a,b,rfl⟩,rfl⟩
  rw [WireCheck.raw_out _ _ t]
  exact t

end OwnMotion

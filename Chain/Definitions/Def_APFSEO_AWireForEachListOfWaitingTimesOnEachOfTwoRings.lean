/-
name: APFSEO_AWireForEachListOfWaitingTimesOnEachOfTwoRings
title: A wire for each list of waiting times on each of two rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: bank, idle, feedbackAt, refreshAt, rounds, segment, programAt, parallelRead. Crossing the input and going one round are wires of the original.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARingCrossedAfterGivenNumbersOfRoundsAndTheFirstTimeItIsSettledAgain
import Definitions.Def_APFSEO_OutputsThatCanBeReachedAfterAPaidServiceByAFreeWord
import Theorems.Thm_APFSEO_With_the_input_crossed_again_before_the_ring_has_settled_two_timings_of_eleven_crossings_and_twenty_nine_rounds_end_one_quarter_turn_on_and_one_quarter_turn_back
import Theorems.Thm_APFSEO_From_one_and_the_same_paid_service_all_sixteen_patterns_of_the_two_rings_outputs_can_be_reached_by_free_words_with_the_whole_task_and_its_bill_kept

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

def bank (z : Mem) (i : Fin 2) : St :=
  if i = 0 then readsCell (firstOf z) else readsCell (secondOf z)

def idle : Wire2 := (fun k => .var k.val,fun j => .var (2+j.val))

def feedbackAt (i : Fin 2) : Wire2 :=
  if i = 0 then feedBack G 0 0 else feedBack G 1 9

def refreshAt (i : Fin 2) : Wire2 :=
  if i = 0 then firstRingWire firstCellIn else secondRingWire secondCellIn

def rounds (i : Fin 2) : ℕ → Wire2
  | 0 => idle
  | n+1 => thenWire G.dims (rounds i n) (refreshAt i)

def segment (i : Fin 2) (h : ℕ) := thenWire G.dims (feedbackAt i) (rounds i h)

def programAt (i : Fin 2) : List ℕ → Wire2
  | [] => idle
  | h :: ds => thenWire G.dims (segment i h) (programAt i ds)

def parallelRead (d e : List ℕ) := thenWire G.dims (programAt 0 d) (programAt 1 e)

end OwnMotion

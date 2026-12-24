/-
name: APFSEO_On_the_original_two_modulators_a_turn_of_one_ring_keeps_the_record_of_its_own_place_so_a_word_that_turns_both_pays_for_both_places
title: On the original two modulators a turn of one ring keeps the record of its own place, so a word that turns both pays for both places
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. left_keeps, right_keeps: each wire keeps one place.
 2. full_prefix, price: a word that starts with the three turns has the whole bill of two.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoSingleTurnsAsWiresOfTheOriginalPairAndTheirCharge
import Theorems.Thm_APFSEO_The_two_runs_are_told_apart_as_well_when_the_whole_pair_takes_a_common_quarter_turn_after_every_step
import Definitions.Def_APFSEO_EveryStepFollowedByACommonQuarterTurnOfThePair

set_option autoImplicit false

set_option linter.unnecessarySeqFocus false

namespace WireCheck

open APFPaper1.Continuation APFMark.Inside APFMark.Wired LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld APFSib.K1Experiments

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open RingExperiment RawRotation

theorem left_keeps : APFMark.Words.keptFrag G G G left = {0} := by
  ext i
  rw [left, APFMark.Words.what_a_wire_keeps, Finset.mem_singleton]
  change (∃ z : Mem, APFMark.Inside.sideAt G.dims G.content i (runWire G.dims knockFirstWire z) ≠
    APFMark.Inside.sideAt G.dims G.content i z) ↔ _
  fin_cases i
  · exact iff_of_true ⟨emptyMem,by rw [(each_knock_is_one_wire_of_the_context_of_two _).1]; decide⟩ rfl
  · refine iff_of_false ?_ (by decide)
    rintro ⟨z,h⟩
    rw [(each_knock_is_one_wire_of_the_context_of_two z).1] at h
    exact h rfl

theorem right_keeps : APFMark.Words.keptFrag G G G right = {1} := by
  ext i
  rw [right, APFMark.Words.what_a_wire_keeps, Finset.mem_singleton]
  change (∃ z : Mem, APFMark.Inside.sideAt G.dims G.content i (runWire G.dims knockSecondWire z) ≠
    APFMark.Inside.sideAt G.dims G.content i z) ↔ _
  fin_cases i
  · refine iff_of_false ?_ (by decide)
    rintro ⟨z,h⟩
    rw [(each_knock_is_one_wire_of_the_context_of_two z).2] at h
    exact h rfl
  · exact iff_of_true ⟨emptyMem,by rw [(each_knock_is_one_wire_of_the_context_of_two _).2]; decide⟩ rfl

theorem full_prefix (w : W) : charge (start w) = Finset.univ := by
  change APFMark.Words.keptFrag G G G right ∪ (APFMark.Words.keptFrag G G G left ∪
    (APFMark.Words.keptFrag G G G right ∪ charge w)) = _
  rw [right_keeps,left_keeps]
  ext i
  fin_cases i <;> simp <;> exact Or.inr (Or.inl rfl)

theorem price (w : W) :
    APFMark.Words.calibration G (charge (start w)) = 2 := by
  rw [full_prefix]
  change (((Finset.univ : Finset (Fin 2)).card : ℕ) : NNReal) = 2
  simp

end WireCheck

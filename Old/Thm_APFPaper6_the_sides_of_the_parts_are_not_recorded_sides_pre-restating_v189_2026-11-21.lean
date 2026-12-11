/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_sides_of_the_parts_are_not_recorded_sides
title: The turn in place changes a side of every joined pair; so with the eight sides listed, a turn that keeps no record breaks the pull-back seat's typed form of B06's twelfth sentence, and with the book of own records it changes what is recorded of every pair
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST, and too late for passes 83 and 84. FOUNDATION_INPUTS revision 2026-11-18.3, read
 on the build machine: B06's current wording has, since revision 2026-11-17.4, "A process that keeps no
 record changes nothing that is recorded."; B02's reading reading_20261114_list_complete, as scoped
 2026-11-18, has "what is recorded of a state is the list of records its held family keeps, the held
 family being the distinctions that read true on it". The pull-back seat's
 Def_APFPaper5_K2_RecordedSideStill (RecordedSideStill, its candidate typing of that sentence; the inputs
 file marks the fidelity as proposed, not certified) and Def_APFPaper5_K2_RecordedClass (heldFamily,
 recordedClass), carried with their bytes unchanged and imported. Its
 Thm_APFPaper5_K2_no_hold_on_the_recorded_side: the header and statements were read; NOT imported.
status: PROVED of SUPPLIED data. A finding against this seat's own reading of passes 83 and 84, in which
 the signs of the eight parts were read as the sides of listed distinctions and the turn in place as a
 hold. B06 is not consumed in a declared form: its twelfth sentence has none.
consumes_inputs: none.
statement:
 - (the_turn_in_place_changes_a_side_of_every_pair) after the turn in place some part of every pair is on
   its other side.
 - (the_word_of_one_turn_keeps_no_record, the_word_of_one_turn_runs_as_the_turn) the test set-up: a word
   of one fragment that keeps no record and runs as the turn in place.
 - (with_the_eight_sides_listed_the_recorded_side_is_not_still) with the eight sides listed, that set-up
   does not meet RecordedSideStill.
 - (what_is_recorded_of_a_pair_for_the_book_of_own_records,
   with_the_book_of_own_records_the_turn_changes_what_is_recorded_of_every_pair) for the book of own
   records, what is recorded of a pair is one unit for each part on its true side, and the turn in place
   changes it for every pair.
not claimed: that the typed form RecordedSideStill is faithful to the sentence. That the turn in place
 keeps no record: that is the author's picture of 2026-11-16 as this seat reads it, and it is what the
 test set-up assumes. What the sides of the parts are, if not recorded sides. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TheTurnAsAWord
import Theorems.Thm_APFPaper6_the_readings_on_the_turn_in_place_and_the_pattern_of_sides
import Theorems.Thm_APFPaper6_the_table_of_the_weight_is_K1s_score_for_a_book_of_own_records

set_option autoImplicit false
open APFPaper1.Continuation APFPaper5.K1 APFPaper5.K2

namespace APFPaper6.TurnRule3

/-- After the turn in place some part of every pair is on its other side. -/
theorem the_turn_in_place_changes_a_side_of_every_pair (ψ : SidedPair) :
    ∃ i, sideOfPart i (turnSided ψ) ≠ sideOfPart i ψ := by
  by_contra hno
  have hall : ∀ i, sideOfPart i (turnSided ψ) = sideOfPart i ψ := by
    intro i
    by_contra hi
    exact hno ⟨i, hi⟩
  have h1 : patternOf (turnSided ψ) = patternOf ψ := funext hall
  rw [the_pattern_after_the_turn_is_the_turn_of_the_pattern] at h1
  exact the_turn_moves_every_pattern _ h1

/-- The word of one turn keeps no record. -/
theorem the_word_of_one_turn_keeps_no_record :
    keptByFragments turnKeepsNoRecord () oneTurnWord = ∅ := by
  simp [oneTurnWord, keptByFragments, turnKeepsNoRecord]

/-- The word of one turn runs as the turn in place. -/
theorem the_word_of_one_turn_runs_as_the_turn (x y : SidedPair) :
    Executes turnStep oneTurnWord x y ↔ y = turnSided x := by
  simp [oneTurnWord, Executes, turnStep, eq_comm]

/-- With the eight sides listed, a turn in place that keeps no record does not leave the recorded side
still: the pull-back seat's typed form of B06's twelfth sentence fails. -/
theorem with_the_eight_sides_listed_the_recorded_side_is_not_still :
    ¬ RecordedSideStill turnStep turnKeepsNoRecord sidesRead allSidesListed := by
  intro h
  let ψ : SidedPair :=
    ⟨((⟨1, 1, 1, 1⟩ : Num4), (⟨1, 1, 1, 1⟩ : Num4)), by unfold EveryPartOnASide; decide⟩
  obtain ⟨i, hi⟩ := the_turn_in_place_changes_a_side_of_every_pair ψ
  exact hi (h () oneTurnWord ψ (turnSided ψ) i the_word_of_one_turn_keeps_no_record
    ((the_word_of_one_turn_runs_as_the_turn ψ (turnSided ψ)).2 rfl) (Finset.mem_univ i))

/-- For the book of own records, what is recorded of a pair is one unit for each part on its true side. -/
theorem what_is_recorded_of_a_pair_for_the_book_of_own_records (ψ : SidedPair) (a : Fin 8) :
    recordedOfAPair ψ a = ind (sideOfPart a ψ) := by
  simp [recordedOfAPair, recordedClass, keptClass, heldFamily, keepsB, noJointRecord, ownRecordMark]

/-- With the book of own records, the turn in place changes what is recorded of every pair. -/
theorem with_the_book_of_own_records_the_turn_changes_what_is_recorded_of_every_pair (ψ : SidedPair) :
    recordedOfAPair (turnSided ψ) ≠ recordedOfAPair ψ := by
  intro h
  obtain ⟨i, hi⟩ := the_turn_in_place_changes_a_side_of_every_pair ψ
  have h2 := congrFun h i
  rw [what_is_recorded_of_a_pair_for_the_book_of_own_records,
    what_is_recorded_of_a_pair_for_the_book_of_own_records] at h2
  apply hi
  cases h3 : sideOfPart i (turnSided ψ) <;> cases h4 : sideOfPart i ψ <;> simp [h3, h4, ind] at h2 ⊢

end APFPaper6.TurnRule3

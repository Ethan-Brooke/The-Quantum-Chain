/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_on_one_heading_a_table_the_same_in_either_order_that_the_common_knock_keeps_has_the_reverse_turn_every_reading_over_exactly_when_self_cancel_and_sides_apart_both_hold
title: The condition in two pieces. On one heading, for a table on pairs of unit ways that is the same in
 either order and that the common knock keeps: the reverse turns every reading over exactly when a way meets
 its reverse as minus what it meets itself, and two ways a knock apart count nothing as a pair. And the
 overlap of 1 December along the knocks is two, nought, minus two, nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 16:12 Pacific: "proceed". A direction, NOT a ruling. The builder's
 MSG_builder_055 of 16:14, point 4: a check of how the words of the ruling of 19 November 05:17 HST are set
 into the tally, against the pull-back seat's records. The pull-back seat's tee-up of 18 November, section 4,
 read in the project: with a way once fully round counted as the reverse, its pair counts by quarter turns
 of what is held are c, t, 0, -t, -c, -t, 0, t, and "sides apart follows". The builder's control of pass 368.
 This seat's definitions of 1 December, imported. No file of the builder's is imported.
status: PROVED, of any whole-number table on pairs of unit ways with the two hypotheses named. NOT shown and
 not claimed: that a count where ways meet is such a table; that either piece holds of it; anything of two
 ways on different headings. No form of an input is typed or proposed.
statement: in words.
 1. (two_unit_ways_on_one_heading_are_the_same_a_knock_apart_reverses_or_a_knock_back_apart) Two unit ways on
    one heading are the same way, a knock apart, reverses, or a knock back apart.
 2. (on_one_heading_the_reverse_turns_every_reading_over_exactly_when_a_way_meets_its_reverse_as_minus_itself_and_ways_a_knock_apart_count_nothing)
    For a table the same in either order that the common knock keeps: the reverse turns every reading on one
    heading over exactly when (i) a way meets its reverse as minus what it meets itself, and (ii) two ways a
    knock apart count nothing as a pair.
 3. (the_overlap_along_the_knocks_is_two_nought_minus_two_nought) The overlap of a unit way with itself is
    two; with its knock, nought; with its reverse, minus two; with its knock back, nought.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.TheConditionInTwoPieces

open APFSib.UnitWays

/-- Statement 1. -/
theorem two_unit_ways_on_one_heading_are_the_same_a_knock_apart_reverses_or_a_knock_back_apart :
    ∀ w w' : UWay, w.1 = w'.1 →
      w' = w ∨ w' = knockU w ∨ w' = oppU w ∨ w' = knockU (oppU w) := by
  decide

/-- Statement 2. -/
theorem on_one_heading_the_reverse_turns_every_reading_over_exactly_when_a_way_meets_its_reverse_as_minus_itself_and_ways_a_knock_apart_count_nothing
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w')
    (hsym : ∀ w w', P w w' = P w' w) :
    (∀ w w' : UWay, w.1 = w'.1 → P (oppU w) w' = -P w w') ↔
      ((∀ w, P (oppU w) w = -P w w) ∧ ∀ w, P (knockU w) w = 0) := by
  have k2 : ∀ w : UWay, knockU (knockU w) = oppU w := by decide
  have k4 : ∀ w : UWay, knockU (knockU (oppU w)) = w := by decide
  have ok : ∀ w : UWay, oppU (knockU w) = knockU (oppU w) := by decide
  have hd : ∀ w : UWay, (knockU w).1 = w.1 := by decide
  constructor
  · intro h
    refine ⟨fun w => h w w rfl, fun w => ?_⟩
    have h1 : P (oppU (knockU w)) w = -P (knockU w) w := h (knockU w) w (hd w)
    have h2 : P (knockU (knockU (oppU w))) (knockU w) = P (knockU (oppU w)) w := hk (knockU (oppU w)) w
    rw [k4 w] at h2
    rw [ok w, ← h2, hsym w (knockU w)] at h1
    linarith
  · rintro ⟨hs, hq⟩ w w' hww'
    have hb : ∀ x : UWay, P (oppU x) (oppU x) = P x x := by
      intro x
      rw [← k2 x, hk, hk]
    rcases two_unit_ways_on_one_heading_are_the_same_a_knock_apart_reverses_or_a_knock_back_apart w w' hww'
      with e | e | e | e
    · rw [e]; exact hs w
    · rw [e]
      have a1 : P (oppU w) (knockU w) = 0 := by
        rw [← k2 w]; exact hq (knockU w)
      have a2 : P w (knockU w) = 0 := by
        rw [hsym w (knockU w)]; exact hq w
      rw [a1, a2]; ring
    · rw [e, hb w, hsym w (oppU w), hs w]; ring
    · rw [e]
      have a1 : P (oppU w) (knockU (oppU w)) = 0 := by
        rw [hsym (oppU w) (knockU (oppU w))]; exact hq (oppU w)
      have a2 : P w (knockU (oppU w)) = 0 := by
        have h2 : P (knockU w) (knockU (knockU (oppU w))) = P w (knockU (oppU w)) := hk w (knockU (oppU w))
        rw [k4 w] at h2
        rw [← h2]; exact hq w
      rw [a1, a2]; ring

/-- Statement 3. -/
theorem the_overlap_along_the_knocks_is_two_nought_minus_two_nought :
    ∀ w : UWay, overlapU w w = 2 ∧ overlapU (knockU w) w = 0 ∧ overlapU (oppU w) w = -2 ∧
      overlapU (knockU (oppU w)) w = 0 := by
  decide

end APFSib.TheConditionInTwoPieces

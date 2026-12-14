/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_the_strips_superposition_form_one_round_is_the_knock_twice_round_the_sign_both_ways_together_nothing_record_144s_two_moves_are_rounds_and_walking_back_a_round_changes_it
title: The strip's superposition form. One round is the knock, twice round is the sign, four times is nothing, the
 round the other way undoes it and differs from it by the sign, and both ways held together side by side leave
 nothing. Of the re-entries with crossings, the turns are exactly the two ways round. Record 144's two moves are
 rounds: the knock of one ring alone on that ring's number, the heading turn on two rings' numbers. A walk back
 that sends the round to the round the other way changes something, so it is the mirror, and the circle's end
 holds with that in place of hσ
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 08:25 Pacific: "this is it - lets go... you can put
 seeker on the hunt here too if that helps", to this seat's question of 08:21: start with tests 1 and 2 of the
 review of that hour (type S1 to S3; derive records 144 and 165 and hσ from them). The review is
 REVIEW_by_the_builder_today_put_together_passes_599_to_604_and_the_Mobius_strips_superposition_form_weighed_as_the
 _sole_input. Also drawn on: the author's view of 7 December (the tube form comes from the Möbius strip in the raw
 form), record 145 (a hold is the occupant's moments of re-entry superposed), pass 602.
status: PROVED as stated, about SUPPLIED definitions (the strip form above; the tree's ring words, heading turn,
 knock and circle's end). Nothing is derived from the inputs.
statement: in words.
 1. The round is pass 602's twistL, and the round the other way is twistR.
 2. The round the other way undoes the round, and the round undoes it.
 3. Twice round is the sign; four times round is nothing; twice round is not nothing.
 4. The two ways round differ by the sign. So both ways held together, side by side, leave nothing, while one
    way alone leaves something wherever there was something.
 5. Read as one Gaussian number, the round is i and the round the other way is minus i.
 6. Of the four re-entries with crossings (none, the first, the second, both), the turns are exactly the two
    ways round.
 7. The knock on a place's two outputs (K2's knock, read with each side as a sign) is one round.
 8. Record 144's moves. The knock of ring k alone multiplies that ring's number by i, the round read as one
    number, and leaves every other ring. The heading turn of rings j and k acts on their two numbers as one
    round, and leaves every other ring.
 9. A walk back of the calculus (a ring map of the Gaussian integers) that sends the round's number to the round
    the other way's, i to minus i, changes something; so it is the mirror.
 10. The circle's end of record (row 880, statement 4) holds with that premise in place of hσ.
note: The reading. Statements 1 to 6 type S1 to S3: the twist, its two senses and their cancelling come out of
 re-entry and one crossing, and statement 6 says the crossing of exactly one side is what makes the round a turn.
 Statements 7 and 8 show record 144's two moves and K2's knock are one operation, the round, taken on a pair of
 the occupant's sides: a ring's two outputs, or two of its rings. Statement 9 shows hσ's "changes something" is
 what walking back a round does under S. Statement 10 puts that into the circle's end.
 What this does not do.
 - It does not remove record 144 or 168 by itself. It shows their moves are the round. That the occupant may take
   a round on any pair of its sides is what S2 would have to say, and record 168's "any two rings" is that scope.
 - It does not remove hσ's other half: that walking back is a map of the calculus.
 - Record 165 (the carrier is the raw form) would be S by identification. That is a reading, not typed.
 - Whether any of this changes the count is for the count walk and the author, under record 147.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
import Definitions.Def_APFOccupant_ThePlacesTwoOutputsAsSignsAndAsOneGaussianNumberThePlainExchangeTheSignedExchangeAndTheTwoTwists
import Theorems.Thm_APFOccupant_an_exchange_of_the_two_outputs_is_a_turn_just_when_one_output_is_crossed_then_it_is_the_quarter_turn_which_output_is_crossed_is_the_hand_and_the_plain_exchange_is_a_mirror
import Definitions.Def_APFSib_TheHeadingTurnOfTwoRingsOfAContextAndTheRealAlgebraTheRingKnocksAndHeadingTurnsGenerate
import Theorems.Thm_APFSib_the_circles_end_needs_only_respect_for_the_common_knock_when_walking_back_is_the_mirror_and_the_sense_or_a_walking_back_that_changes_something_must_stay
import Theorems.Thm_APFOccupant_the_occupants_calculus_tested_the_unit_ways_meet_it_its_tally_reads_only_oriented_multiplicity_runs_compose_and_the_only_walk_back_other_than_none_is_the_mirror
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

namespace APFOccupant.StripForm
open APFOccupant.StripCircuit

theorem round_apply {R : Type*} [Neg R] (x : R × R) : round x = (-x.2, x.1) := rfl
theorem roundBack_apply {R : Type*} [Neg R] (x : R × R) : roundBack x = (x.2, -x.1) := rfl

theorem the_round_is_the_twist_with_the_first_crossed (x : ℤ × ℤ) : round x = twistL x := rfl
theorem the_round_the_other_way_is_the_reverse_twist (x : ℤ × ℤ) : roundBack x = twistR x := rfl

theorem the_round_the_other_way_undoes_the_round {R : Type*} [Ring R] (x : R × R) :
    roundBack (round x) = x ∧ round (roundBack x) = x := by
  constructor <;> simp [round_apply, roundBack_apply]

theorem twice_round_is_the_sign {R : Type*} [Ring R] (x : R × R) : round (round x) = -x := by
  simp [round_apply, Prod.ext_iff]

theorem four_times_round_is_nothing {R : Type*} [Ring R] (x : R × R) :
    round (round (round (round x))) = x := by
  rw [twice_round_is_the_sign, twice_round_is_the_sign, neg_neg]

theorem the_two_ways_round_differ_by_the_sign {R : Type*} [Ring R] (x : R × R) : roundBack x = -round x := by
  simp [round_apply, roundBack_apply]

theorem held_both_ways_at_once_side_by_side_leaves_nothing {R : Type*} [Ring R] (x : R × R) :
    bothWays x = 0 := by
  rw [bothWays, the_two_ways_round_differ_by_the_sign, add_neg_cancel]

theorem one_way_alone_is_not_nothing {R : Type*} [Ring R] (x : R × R) (hx : x ≠ 0) : round x ≠ 0 := by
  intro h
  apply hx
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [round_apply] at h1 h2
  exact Prod.ext h2 h1

theorem twice_round_is_not_nothing : round (round ((1, 0) : ℤ × ℤ)) ≠ (1, 0) := by decide

theorem read_as_one_gaussian_number_the_round_is_i_and_the_other_way_minus_i (x : ℤ × ℤ) :
    toG (round x) = iU * toG x ∧ toG (roundBack x) = -iU * toG x := by
  constructor <;> ext <;> simp [toG, round_apply, roundBack_apply, iU, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem the_knock_on_a_places_two_outputs_is_one_round (x : Bool × Bool) :
    sgnPair (APFPaper5.K2.RunOfKnocks.knock x) = round (sgnPair x) := by
  cases x with
  | mk a b => cases a <;> cases b <;> rfl

open APFOccupant.RingWords APFSib.HeadingTurn Matrix in
theorem the_heading_turn_of_two_rings_is_one_round_on_their_numbers {n : ℕ} (j k : Fin n) (hjk : j ≠ k)
    (v : Fin n → ℂ) :
    ((headTurn j k).mulVec v j, (headTurn j k).mulVec v k) = round (v j, v k) ∧
      ∀ a, a ≠ j → a ≠ k → (headTurn j k).mulVec v a = v a := by
  have h1 : (headTurn j k).mulVec v j = -v k := by
    simp only [mulVec, dotProduct, headTurn, of_apply]
    rw [Finset.sum_eq_single k] <;> simp_all
  have h2 : (headTurn j k).mulVec v k = v j := by
    simp only [mulVec, dotProduct, headTurn, of_apply]
    rw [Finset.sum_eq_single j] <;> simp_all [Ne.symm hjk]
  refine ⟨?_, ?_⟩
  · rw [round_apply, h1, h2]
  · intro a ha hb
    simp only [mulVec, dotProduct, headTurn, of_apply]
    rw [Finset.sum_eq_single a]
    · simp [ha, hb]
    · intro b _ hba; simp [ha, hb, Ne.symm hba]
    · simp

open APFOccupant.RingWords Matrix in
theorem the_knock_of_one_ring_alone_is_one_round_read_as_one_number {n : ℕ} (k : Fin n) (v : Fin n → ℂ) :
    (D k).mulVec v k = Complex.I * v k ∧ ∀ a, a ≠ k → (D k).mulVec v a = v a := by
  refine ⟨?_, ?_⟩
  · simp [D, mulVec_diagonal]
  · intro a ha; simp [D, mulVec_diagonal, ha]

theorem iU_to_complex : ((iU : GaussianInt) : ℂ) = Complex.I := by
  simp [iU, Complex.ext_iff]

theorem a_walk_back_that_sends_the_round_to_the_round_the_other_way_changes_something
    (σ : GaussianInt →+* GaussianInt) (hS : σ iU = -iU) : ∃ z, σ z ≠ z :=
  ⟨iU, by rw [hS]; exact (the_quarter_turn_is_not_its_reverse).symm⟩

theorem so_it_is_the_mirror (σ : GaussianInt →+* GaussianInt) (hS : σ iU = -iU) : ∀ z, σ z = star z :=
  APFOccupant.Test.a_walk_back_that_changes_something_is_the_mirror σ
    (a_walk_back_that_sends_the_round_to_the_round_the_other_way_changes_something σ hS)

theorem a_reentry_with_crossings_is_a_turn_just_when_it_is_one_of_the_two_ways_round (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (∃ c : GaussianInt, ∀ x, toG (signedExchange a b x) = c * toG x) ↔
      (signedExchange a b = round ∨ signedExchange a b = roundBack) := by
  rw [a_signed_exchange_is_a_turn_just_when_one_part_is_crossed]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · constructor
    · intro h; norm_num at h
    · rintro (h | h)
      · have := congrFun h (0, 1); simp [signedExchange, round_apply] at this
      · have := congrFun h (1, 0); simp [signedExchange, roundBack_apply] at this
  · constructor
    · intro _; right; funext x; simp [signedExchange, roundBack_apply]
    · intro _; norm_num
  · constructor
    · intro _; left; funext x; simp [signedExchange, round_apply]
    · intro _; norm_num
  · constructor
    · intro h; norm_num at h
    · rintro (h | h)
      · have := congrFun h (1, 0); simp [signedExchange, round_apply] at this
      · have := congrFun h (0, 1); simp [signedExchange, roundBack_apply] at this

open APFOccupant.AnyRings APFOccupant.Crossings APFOriented APFSib.CrossingKeepsTheKnock in
theorem the_circles_end_with_walking_back_the_occupants_round_the_other_way {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt) (hsize : ∀ l z, (cross l (iG * z)).norm = (cross l z).norm)
    (σ : GaussianInt →+* GaussianInt) (hS : σ iU = -iU) (carried : L → WayN 1 → ℤ)
    (hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L)
    (hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
      omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
      omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) :=
  APFSib.TheKnockRespected.the_circles_end_with_the_knock_respected_and_walking_back_the_mirror cross hsize σ
    (a_walk_back_that_sends_the_round_to_the_round_the_other_way_changes_something σ hS) carried hread l₀ hJ3

end APFOccupant.StripForm

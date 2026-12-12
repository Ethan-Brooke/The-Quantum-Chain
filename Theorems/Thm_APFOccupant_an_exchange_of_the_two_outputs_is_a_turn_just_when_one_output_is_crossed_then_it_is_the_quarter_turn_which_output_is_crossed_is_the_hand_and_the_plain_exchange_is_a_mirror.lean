/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_an_exchange_of_the_two_outputs_is_a_turn_just_when_one_output_is_crossed_then_it_is_the_quarter_turn_which_output_is_crossed_is_the_hand_and_the_plain_exchange_is_a_mirror
title: An exchange of a place's two outputs, with or without crossings, is a turn of the number they make just when exactly one output is crossed. Then it is the quarter turn, i or minus i, and which output is crossed is the hand. Done twice it is the sign turned, and done four times nothing. The plain exchange is no turn but a mirror: i times the conjugate. The mirror carries one twist to the other, and no turn does. The knock on a place's two outputs is the twist with the first crossed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 07:31 Pacific: "Yes formalize". That answered this
 seat's question of 07:28: should it type in one file that a signed exchange is the knock, that a plain exchange
 gives only a sign, and that the twist's sense is the hand. Before that, the author at 07:28: "Could it go around
 twice because I'm super position would need it to go in both directions?" Also drawn on: Sib's BOOKMARK of
 9 December (the hand and the arrow fixed together, held in the raw form's twist); the 14 November ruling (the
 raw form has no side); record 104 (a sign turned); row 555 (the quarter turn is the rings exchanged, then
 ring 0 knocked twice); record 122's definition file (the knock on a place's two outputs).
status: PROVED as stated. Arithmetic of pairs of whole numbers and of Gaussian integers, and the K2 knock as
 defined. Nothing is derived from the inputs.
statement: in words.
 1. The plain exchange done twice is nothing. It is the exchange with neither part crossed.
 2. The twists are the exchange with one part crossed: twistL crosses the first, twistR the second.
    - Each done twice is both parts crossed: the sign turned.
    - Each done four times is nothing.
    - Twice is not nothing.
 3. Going one way against the other, the two twists differ by the sign, and each undoes the other.
 4. Read as one Gaussian number:
    - twistL is the quarter turn i, and twistR is its reverse, minus i;
    - i is not minus i;
    - the plain exchange is i times the conjugate.
 5. An exchange with signs a and b is a turn (multiplication by one Gaussian number, the same for every pair)
    just when a is minus b, that is, just when exactly one part is crossed. So the plain exchange is no turn, and
    neither is the exchange with both parts crossed.
 6. The mirror (the plain exchange) carries twistL to twistR. No turn does: a Gaussian number c with
    c i z = −i c z for every z is nought.
 7. The knock on a place's two outputs (record 122's file), read with each side as a sign, is twistL. So, read as
    one Gaussian number, the knock is the quarter turn i.
note: The reading. Take one circuit of the raw form's strip to act on a carrier whose two parts are its two sides
 (the raw form has no side, 14 November). With no twist the circuit is the plain exchange: by statements 1, 4
 and 5 it is a mirror, of order two, and no turn, so a strip with no twist gives only a sign. With a twist it is
 an exchange with one part crossed: by statements 2, 4 and 5 it is the quarter turn, the sign turned after two
 circuits (record 104), and home after four. By statements 4 and 6 the twist's sense is the hand: i or minus i,
 told apart by no turn, carried one to the other only by a mirror. By statement 7 the knock is the twist of one
 sense. That is the author's 07:28 question, in this algebra: the two directions compared are twice round, and
 they differ by the sign (statement 3).
 What this is not.
 - It does not show that a circuit of the raw form's strip acts as an exchange of its two sides, plain or
   twisted. That is a reading.
 - It does not show that any loop of the grid is such a circuit. That is the open link (the author's view of
   7 December), and it is what one hand would need.
 - It does not type the half-angle rule for turns of space. The exchange stands in for the strip's half turn of
   the side.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_ThePlacesTwoOutputsAsSignsAndAsOneGaussianNumberThePlainExchangeTheSignedExchangeAndTheTwoTwists
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFOccupant.StripCircuit

/-! ### 1. The plain exchange -/

theorem the_plain_exchange_done_twice_is_nothing (x : ℤ × ℤ) : exchange (exchange x) = x := rfl

theorem the_plain_exchange_is_the_signed_exchange_with_no_part_crossed (x : ℤ × ℤ) :
    exchange x = signedExchange 1 1 x := by
  simp [exchange, signedExchange]

/-! ### 2. The twists -/

theorem twistL_is_the_signed_exchange_with_the_first_part_crossed (x : ℤ × ℤ) :
    twistL x = signedExchange (-1) 1 x := by
  simp [twistL, signedExchange]

theorem twistR_is_the_signed_exchange_with_the_second_part_crossed (x : ℤ × ℤ) :
    twistR x = signedExchange 1 (-1) x := by
  simp [twistR, signedExchange]

theorem a_twist_is_the_plain_exchange_then_one_part_crossed (x : ℤ × ℤ) :
    twistL x = (-(exchange x).1, (exchange x).2) ∧ twistR x = ((exchange x).1, -(exchange x).2) :=
  ⟨rfl, rfl⟩

theorem a_twist_done_twice_is_both_parts_crossed (x : ℤ × ℤ) :
    twistL (twistL x) = negPair x ∧ twistR (twistR x) = negPair x := by
  constructor <;> simp [twistL, twistR, negPair]

theorem a_twist_done_four_times_is_nothing (x : ℤ × ℤ) :
    twistL (twistL (twistL (twistL x))) = x ∧ twistR (twistR (twistR (twistR x))) = x := by
  constructor <;> simp [twistL, twistR]

theorem a_twist_done_twice_is_not_nothing :
    twistL (twistL (1, 0)) ≠ (1, 0) ∧ twistR (twistR (1, 0)) ≠ (1, 0) := by
  decide

/-! ### 3. One way against the other -/

theorem going_one_way_against_the_other_the_two_twists_differ_by_the_sign (x : ℤ × ℤ) :
    twistL x = negPair (twistR x) := by
  simp [twistL, twistR, negPair]

theorem each_twist_undoes_the_other (x : ℤ × ℤ) : twistL (twistR x) = x ∧ twistR (twistL x) = x := by
  constructor <;> simp [twistL, twistR]

/-! ### 4. Read as one Gaussian number -/

theorem twistL_read_as_one_gaussian_number_is_the_quarter_turn (x : ℤ × ℤ) :
    toG (twistL x) = iU * toG x := by
  ext <;> simp [toG, twistL, iU, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem twistR_read_as_one_gaussian_number_is_the_reverse_quarter_turn (x : ℤ × ℤ) :
    toG (twistR x) = -iU * toG x := by
  ext <;> simp [toG, twistR, iU, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem the_quarter_turn_is_not_its_reverse : iU ≠ -iU := by
  intro h
  have := congrArg Zsqrtd.im h
  simp [iU] at this

theorem the_plain_exchange_read_as_one_gaussian_number_is_i_times_the_conjugate (x : ℤ × ℤ) :
    toG (exchange x) = iU * star (toG x) := by
  ext <;> simp [toG, exchange, iU, Zsqrtd.re_mul, Zsqrtd.im_mul]

/-! ### 5. Which exchanges are turns -/

theorem a_signed_exchange_is_a_turn_just_when_one_part_is_crossed (a b : ℤ) :
    (∃ c : GaussianInt, ∀ x, toG (signedExchange a b x) = c * toG x) ↔ a = -b := by
  constructor
  · rintro ⟨c, hc⟩
    have i1 := congrArg Zsqrtd.im (hc (1, 0))
    have r2 := congrArg Zsqrtd.re (hc (0, 1))
    simp [toG, signedExchange, Zsqrtd.re_mul, Zsqrtd.im_mul] at i1 r2
    linarith
  · intro h
    refine ⟨⟨0, b⟩, fun x => ?_⟩
    ext <;> simp [toG, signedExchange, Zsqrtd.re_mul, Zsqrtd.im_mul, h]

theorem the_plain_exchange_is_no_turn : ¬ ∃ c : GaussianInt, ∀ x, toG (exchange x) = c * toG x := by
  rintro ⟨c, hc⟩
  have h : (1 : ℤ) = -1 := (a_signed_exchange_is_a_turn_just_when_one_part_is_crossed 1 1).1
    ⟨c, fun x => by rw [← the_plain_exchange_is_the_signed_exchange_with_no_part_crossed]; exact hc x⟩
  omega

theorem the_exchange_with_both_parts_crossed_is_no_turn :
    ¬ ∃ c : GaussianInt, ∀ x, toG (signedExchange (-1) (-1) x) = c * toG x := by
  intro h
  have := (a_signed_exchange_is_a_turn_just_when_one_part_is_crossed (-1) (-1)).1 h
  omega

/-! ### 6. The hand: a mirror carries one twist to the other, and no turn does -/

theorem the_mirror_carries_one_twist_to_the_other (x : ℤ × ℤ) : exchange (twistL (exchange x)) = twistR x :=
  rfl

theorem no_turn_carries_one_twist_to_the_other (c : GaussianInt)
    (h : ∀ z : GaussianInt, c * (iU * z) = -iU * (c * z)) : c = 0 := by
  have r := congrArg Zsqrtd.re (h 1)
  have i := congrArg Zsqrtd.im (h 1)
  simp [iU, Zsqrtd.re_mul, Zsqrtd.im_mul] at r i
  ext <;> simp <;> omega

/-! ### 7. The knock on a place's two outputs -/

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> rfl

theorem the_knock_on_a_places_two_outputs_is_the_twist_with_the_first_crossed (x : Bool × Bool) :
    sgnPair (APFPaper5.K2.RunOfKnocks.knock x) = twistL (sgnPair x) := by
  obtain ⟨a, b⟩ := x
  simp [sgnPair, APFPaper5.K2.RunOfKnocks.knock, twistL, sgn_not]

theorem so_read_as_one_gaussian_number_the_knock_is_the_quarter_turn (x : Bool × Bool) :
    toG (sgnPair (APFPaper5.K2.RunOfKnocks.knock x)) = iU * toG (sgnPair x) := by
  rw [the_knock_on_a_places_two_outputs_is_the_twist_with_the_first_crossed,
    twistL_read_as_one_gaussian_number_is_the_quarter_turn]

/-! ### The file's theorem -/

theorem an_exchange_of_the_two_outputs_is_a_turn_just_when_one_is_crossed_and_its_sense_is_the_hand :
    (¬ ∃ c : GaussianInt, ∀ x, toG (exchange x) = c * toG x) ∧
    (∀ x, toG (twistL x) = iU * toG x) ∧ (∀ x, toG (twistR x) = -iU * toG x) ∧ iU ≠ -iU ∧
    (∀ a b : ℤ, (∃ c : GaussianInt, ∀ x, toG (signedExchange a b x) = c * toG x) ↔ a = -b) ∧
    (∀ x, exchange (twistL (exchange x)) = twistR x) ∧
    (∀ c : GaussianInt, (∀ z : GaussianInt, c * (iU * z) = -iU * (c * z)) → c = 0) ∧
    (∀ x : Bool × Bool, toG (sgnPair (APFPaper5.K2.RunOfKnocks.knock x)) = iU * toG (sgnPair x)) :=
  ⟨the_plain_exchange_is_no_turn, twistL_read_as_one_gaussian_number_is_the_quarter_turn,
    twistR_read_as_one_gaussian_number_is_the_reverse_quarter_turn, the_quarter_turn_is_not_its_reverse,
    a_signed_exchange_is_a_turn_just_when_one_part_is_crossed, the_mirror_carries_one_twist_to_the_other,
    no_turn_carries_one_twist_to_the_other, so_read_as_one_gaussian_number_the_knock_is_the_quarter_turn⟩

end APFOccupant.StripCircuit

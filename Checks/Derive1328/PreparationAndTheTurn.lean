import Derive1328.CarryingGoesWithTheKnock
import Z44Link

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links
open Complex (I)
open APFSib.CarryingAndTheKnock (toC cm toC_injective read_as_two_complex_numbers_the_knock_is_i_times)

namespace APFSib.PreparationAndTheTurn

/-- The grid's relay. -/
abbrev relay := APFPaper6.MarkWorld.relay

/-- 1. The Seeker's first split (044, `scatter44`) is the relay: his amplitudes at `plus44` and `minus44` are the
relay's part with the axis and its part against it. -/
theorem the_seekers_first_split_is_the_relay (v : Num4) : Seeker.Split044.amps44 v = relay v := rfl

/-- 2. Read as two complex numbers `(U, V)`, the relay is `(U + i V, U - i V)`. -/
theorem read_as_two_complex_numbers_the_relay_is_U_plus_iV_and_U_minus_iV (q : Num4) :
    toC (relay q) = ((toC q).1 + I * (toC q).2, (toC q).1 - I * (toC q).2) := by
  simp only [toC, relay, APFPaper6.MarkWorld.relay, Prod.mk.injEq]
  push_cast
  constructor <;> (ring_nf; simp only [Complex.I_sq]; ring)

/-- 3. The relay's part with the axis is i times its part against it exactly when the number's two parts are
equal; and minus i times it exactly when they are opposite. -/
theorem the_relays_outputs_are_a_quarter_turn_apart_exactly_when_the_numbers_parts_are_equal_or_opposite
    (q : Num4) :
    ((toC (relay q)).1 = I * (toC (relay q)).2 ↔ (toC q).1 = (toC q).2) ∧
      ((toC (relay q)).1 = -I * (toC (relay q)).2 ↔ (toC q).1 = -(toC q).2) := by
  rw [read_as_two_complex_numbers_the_relay_is_U_plus_iV_and_U_minus_iV]
  simp only
  have hI : I * I = -1 := Complex.I_mul_I
  constructor
  · constructor
    · intro h
      have : (1 - I) * ((toC q).1 - (toC q).2) = 0 := by linear_combination h - (toC q).2 * hI
      have h1 : (1 - I) ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1)
    · intro h; linear_combination (1 - I) * h + (toC q).2 * hI
  · constructor
    · intro h
      have : (1 + I) * ((toC q).1 + (toC q).2) = 0 := by linear_combination h + (toC q).2 * hI
      have h1 : (1 + I) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left h1)
    · intro h; linear_combination (1 + I) * h - (toC q).2 * hI

/-- 4. The Seeker's two preparations at the site: A (`b44 false`) has its two parts equal, B (`b44 true`)
opposite. They differ by a sign, a real number; the quarter turn between his `u` and `v` is the relay's. -/
theorem the_seekers_A_has_equal_parts_and_B_opposite_parts :
    (toC (Seeker.Split044.b44 false)).1 = (toC (Seeker.Split044.b44 false)).2 ∧
      (toC (Seeker.Split044.b44 true)).1 = -(toC (Seeker.Split044.b44 true)).2 := by
  simp [toC, Seeker.Split044.b44]

/-- The hand turned over: each part read with `-i` for `i`. -/
def flip (q : Num4) : Num4 := ⟨q.r, -q.x, q.y, -q.z⟩

theorem toC_flip (q : Num4) : toC (flip q) = (star (toC q).1, star (toC q).2) := by
  simp only [toC, flip, Prod.mk.injEq]
  constructor <;> apply Complex.ext <;> simp

/-- The relay in the other hand. -/
def flippedRelay (q : Num4) : Num4 := flip (relay (flip q))

/-- The knock in the other hand. -/
def flippedKnock (q : Num4) : Num4 := flip (iTurn (flip q))

theorem flip_flip (q : Num4) : flip (flip q) = q := by
  simp [flip]

/-- 5. In the other hand the knock reads as minus i times and the relay as `(U - i V, U + i V)`; and the relay
goes with the knock there as it does here. So turning the hand over changes the knock's unit and the relay's
together. -/
theorem in_the_other_hand_the_knock_is_minus_i_times_the_relay_is_U_minus_iV_U_plus_iV_and_they_go_together
    (q : Num4) :
    toC (flippedKnock q) = cm (-I) (toC q) ∧
    toC (flippedRelay q) = ((toC q).1 - I * (toC q).2, (toC q).1 + I * (toC q).2) ∧
      flippedRelay (flippedKnock q) = flippedKnock (flippedRelay q) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [flippedKnock, flip, toC, cm, iTurn, turnInPlace, qmul, Prod.mk.injEq]
    push_cast
    constructor <;> ring_nf <;> simp [Complex.I_sq]
  · simp only [flippedRelay, flip, toC, relay, APFPaper6.MarkWorld.relay, Prod.mk.injEq]
    push_cast
    constructor <;> (ring_nf; simp only [Complex.I_sq]; ring)
  · simp only [flippedRelay, flippedKnock, flip, relay, APFPaper6.MarkWorld.relay, iTurn, turnInPlace, qmul]
    ext <;> simp <;> ring

/-- 6. **Whichever the hand.** In each hand, the relay's part with the axis is the knock's own unit (`i` here,
`-i` in the other hand) times its part against it exactly when the number's two parts are equal. So A, with equal
parts, turns as the knock does in either hand, and B the other way. -/
theorem whichever_the_hand_a_number_turns_with_the_carrying_exactly_when_its_two_parts_are_equal (q : Num4) :
    ((toC (relay q)).1 = I * (toC (relay q)).2 ↔ (toC q).1 = (toC q).2) ∧
      ((toC (flippedRelay q)).1 = -I * (toC (flippedRelay q)).2 ↔ (toC q).1 = (toC q).2) := by
  refine ⟨(the_relays_outputs_are_a_quarter_turn_apart_exactly_when_the_numbers_parts_are_equal_or_opposite q).1,
    ?_⟩
  rw [(in_the_other_hand_the_knock_is_minus_i_times_the_relay_is_U_minus_iV_U_plus_iV_and_they_go_together q).2.1]
  simp only
  have hI : I * I = -1 := Complex.I_mul_I
  constructor
  · intro h
    have : (1 + I) * ((toC q).1 - (toC q).2) = 0 := by linear_combination h - (toC q).2 * hI
    have h1 : (1 + I) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1)
  · intro h; linear_combination (1 + I) * h + (toC q).2 * hI

/-- 7. The Seeker's preparations are the same in either hand: turning the hand over leaves A and B as they are. -/
theorem turning_the_hand_over_leaves_the_seekers_A_and_B_as_they_are (b : Bool) :
    flip (Seeker.Split044.b44 b) = Seeker.Split044.b44 b := by
  cases b <;> rfl

/-- 8. So, together: A turns with the carrying and B against it, in the relay's hand and in the other. -/
theorem A_turns_with_the_carrying_and_B_against_it_in_either_hand :
    (toC (relay (Seeker.Split044.b44 false))).1 = I * (toC (relay (Seeker.Split044.b44 false))).2 ∧
    (toC (flippedRelay (Seeker.Split044.b44 false))).1 =
      -I * (toC (flippedRelay (Seeker.Split044.b44 false))).2 ∧
    (toC (relay (Seeker.Split044.b44 true))).1 = -I * (toC (relay (Seeker.Split044.b44 true))).2 ∧
    (toC (flippedRelay (Seeker.Split044.b44 true))).1 ≠
      -I * (toC (flippedRelay (Seeker.Split044.b44 true))).2 := by
  obtain ⟨hA, hB⟩ := the_seekers_A_has_equal_parts_and_B_opposite_parts
  refine ⟨(whichever_the_hand_a_number_turns_with_the_carrying_exactly_when_its_two_parts_are_equal _).1.2 hA,
    (whichever_the_hand_a_number_turns_with_the_carrying_exactly_when_its_two_parts_are_equal _).2.2 hA,
    (the_relays_outputs_are_a_quarter_turn_apart_exactly_when_the_numbers_parts_are_equal_or_opposite _).2.2 hB,
    fun h => ?_⟩
  have := (whichever_the_hand_a_number_turns_with_the_carrying_exactly_when_its_two_parts_are_equal _).2.1 h
  simp [toC, Seeker.Split044.b44] at this
  norm_num at this

end APFSib.PreparationAndTheTurn

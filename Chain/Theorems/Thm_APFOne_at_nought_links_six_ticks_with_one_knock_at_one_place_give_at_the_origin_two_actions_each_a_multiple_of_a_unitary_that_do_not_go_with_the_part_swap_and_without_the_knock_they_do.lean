/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_at_nought_links_six_ticks_with_one_knock_at_one_place_give_at_the_origin_two_actions_each_a_multiple_of_a_unitary_that_do_not_go_with_the_part_swap_and_without_the_knock_they_do
title: At nought links, six ticks with one knock at one place give, at the origin, two actions that are each a
 multiple of a unitary and do not go with the exchange of a way's two parts; the same six ticks without the knock do
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 22:08 Pacific: "Yes, need to get this on the tree", to
 this seat's plan of 22:06, step 2: the generation test at nought links with the occupant's knock, on the world's own
 actions. A direction; not a ruling. Pass 284 (28 November), its evidence returning_lists_commute.py: at nought links
 every list of 2, 4 or 6 ticks whose action at a place is a multiple of a unitary goes with the exchange of the two
 parts (it is a + b X); under the tube form some do not, which is where the unitary closure (KProcessUnitary, as ruled
 28 November) may need the tube form. This seat's script knock_gen.py of tonight, in the package: with one knock at
 one place inserted, such lists that do not go with the exchange appear at nought links. The two words here are two of
 them. Sib's R2 files for the knock at one place and the run through nought links (row 479's definitions).
status: PROVED by evaluation, of the definitions on file. SUPPLIED: the grid's tick at nought links and the knock at
 one place, as in row 479. Each statement is about one word from one start, read at the origin only: what the word
 leaves at other places is not read.
statement: in words. A way's number at a place has two parts, a = r + i x and b = y + i z. Start with e1 (a = 1) or
 e2 (b = 1) at the origin. The six ticks are along the first, first, first, second, first and second axes, at nought
 links. Read the number the run leaves at the origin.
 1. With the knock at (-1, 0, 0) alone before the second tick (word A): from e1, (-3 - i, 3 + i); from e2,
    (1 + 3i, 1 + 3i).
 2. With the knock at (-1, 0, 0) alone before the fourth tick (word B): from e1, (-1 + i, 3 + i); from e2,
    (1 + 3i, -1 + i).
 3. With no knock (word C): from e1, (2i, 4); from e2, (4, 2i).
 4. So C goes with the exchange of the two parts: what e1 leaves on the first heading is what e2 leaves on the
    second, and the other way round. A does not: e1's first part is not e2's second. B does not: e1's second part is
    not e2's first.
 5. A and B are each a multiple of a unitary: for each, what e1 leaves and what e2 leaves have one weight (20 for
    A, 12 for B) and are orthogonal.
note: By hand, from the numbers above, not typed. A and B do not commute. Up to a common factor, A
 turns by an angle whose cosine is -4/5 and B by one whose cosine is -2/3; by Niven's theorem neither angle is a
 rational part of a full turn, so each has infinite order, about two different axes. Two such turns generate a dense
 set of the turns of a two-part number, up to phase. So the shape of the unitary closure, which pass 284 found at
 nought links only by the tube form, comes here from one knock at one place. The script finds C itself of infinite
 order about the exchange's axis, as pass 284's a + b X allows. WHAT IT DOES NOT SHOW. That the knock at one place is
 admitted, or at what price. That KProcessUnitary holds: that asks every unitary approached by the action of a
 process on every state, and the density above is by hand and of these words' actions at the origin. Anything under
 the tube form, or with the occupant at another place. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_SibsR2AHeldPlaceAtNoughtLinksTheKnockAtOnePlaceSixTicksWithItBetweenTheTwoRoundsTheRowAndTableTheyReadAndAFieldMovedAlongTheGrid

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFBridge

namespace APFOne.HeldPlace

/-- **1. Word A, from e1 and from e2.** -/
theorem word_A_with_the_knock_before_the_second_tick :
    runThrough noLinks [.tick 0, .tick 0, .tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0] (onlyAt ⟨0, 0, 0⟩ e1))) ⟨0, 0, 0⟩ = ⟨-3, -1, 3, 1⟩ ∧
      runThrough noLinks [.tick 0, .tick 0, .tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0] (onlyAt ⟨0, 0, 0⟩ e2))) ⟨0, 0, 0⟩ = ⟨1, 3, 1, 3⟩ := by
  constructor <;> decide

/-- **2. Word B, from e1 and from e2.** -/
theorem word_B_with_the_knock_before_the_fourth_tick :
    runThrough noLinks [.tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0, .tick 0, .tick 0] (onlyAt ⟨0, 0, 0⟩ e1))) ⟨0, 0, 0⟩ =
        ⟨-1, 1, 3, 1⟩ ∧
      runThrough noLinks [.tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0, .tick 0, .tick 0] (onlyAt ⟨0, 0, 0⟩ e2))) ⟨0, 0, 0⟩ =
        ⟨1, 3, -1, 1⟩ := by
  constructor <;> decide

/-- **3. Word C, the same six ticks with no knock.** -/
theorem word_C_with_no_knock :
    runThrough noLinks [.tick 0, .tick 0, .tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ e1) ⟨0, 0, 0⟩ =
        ⟨0, 2, 4, 0⟩ ∧
      runThrough noLinks [.tick 0, .tick 0, .tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ e2) ⟨0, 0, 0⟩ =
        ⟨4, 0, 0, 2⟩ := by
  constructor <;> decide

/-- **4. C goes with the exchange of the two parts: what e1 leaves on the first heading is what e2 leaves on the
second, and what e1 leaves on the second is what e2 leaves on the first.** -/
theorem word_C_goes_with_the_exchange_of_the_two_parts :
    let c1 := runThrough noLinks [.tick 0, .tick 0, .tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ e1) ⟨0, 0, 0⟩
    let c2 := runThrough noLinks [.tick 0, .tick 0, .tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ e2) ⟨0, 0, 0⟩
    (c1.r = c2.y ∧ c1.x = c2.z) ∧ (c1.y = c2.r ∧ c1.z = c2.x) := by
  intro c1 c2
  simp only [c1, c2, word_C_with_no_knock.1, word_C_with_no_knock.2]
  decide

/-- **4. Word A does not: what e1 leaves on the first heading is not what e2 leaves on the second.** -/
theorem word_A_does_not_go_with_the_exchange_of_the_two_parts :
    let a1 := runThrough noLinks [.tick 0, .tick 0, .tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0] (onlyAt ⟨0, 0, 0⟩ e1))) ⟨0, 0, 0⟩
    let a2 := runThrough noLinks [.tick 0, .tick 0, .tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0] (onlyAt ⟨0, 0, 0⟩ e2))) ⟨0, 0, 0⟩
    ¬ (a1.r = a2.y ∧ a1.x = a2.z) := by
  intro a1 a2
  simp only [a1, a2, word_A_with_the_knock_before_the_second_tick.1, word_A_with_the_knock_before_the_second_tick.2]
  decide

/-- **4. Word B does not: what e1 leaves on the second heading is not what e2 leaves on the first.** -/
theorem word_B_does_not_go_with_the_exchange_of_the_two_parts :
    let b1 := runThrough noLinks [.tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0, .tick 0, .tick 0] (onlyAt ⟨0, 0, 0⟩ e1))) ⟨0, 0, 0⟩
    let b2 := runThrough noLinks [.tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0, .tick 0, .tick 0] (onlyAt ⟨0, 0, 0⟩ e2))) ⟨0, 0, 0⟩
    ¬ (b1.y = b2.r ∧ b1.z = b2.x) := by
  intro b1 b2
  simp only [b1, b2, word_B_with_the_knock_before_the_fourth_tick.1, word_B_with_the_knock_before_the_fourth_tick.2]
  decide

/-- **5. A and B are each a multiple of a unitary: what e1 leaves and what e2 leaves have one weight, 20 for A and 12
for B, and are orthogonal (both the real and the imaginary part of their product, the first conjugated, are
nought).** -/
theorem words_A_and_B_are_each_a_multiple_of_a_unitary :
    (let a1 := runThrough noLinks [.tick 0, .tick 0, .tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0] (onlyAt ⟨0, 0, 0⟩ e1))) ⟨0, 0, 0⟩
     let a2 := runThrough noLinks [.tick 0, .tick 0, .tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0] (onlyAt ⟨0, 0, 0⟩ e2))) ⟨0, 0, 0⟩
     weight a1 = 20 ∧ weight a2 = 20 ∧
       a1.r * a2.r + a1.x * a2.x + a1.y * a2.y + a1.z * a2.z = 0 ∧
       a1.r * a2.x - a1.x * a2.r + a1.y * a2.z - a1.z * a2.y = 0) ∧
    (let b1 := runThrough noLinks [.tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0, .tick 0, .tick 0] (onlyAt ⟨0, 0, 0⟩ e1))) ⟨0, 0, 0⟩
     let b2 := runThrough noLinks [.tick 1, .tick 0, .tick 1]
        (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0, .tick 0, .tick 0] (onlyAt ⟨0, 0, 0⟩ e2))) ⟨0, 0, 0⟩
     weight b1 = 12 ∧ weight b2 = 12 ∧
       b1.r * b2.r + b1.x * b2.x + b1.y * b2.y + b1.z * b2.z = 0 ∧
       b1.r * b2.x - b1.x * b2.r + b1.y * b2.z - b1.z * b2.y = 0) := by
  refine ⟨?_, ?_⟩
  · simp only [word_A_with_the_knock_before_the_second_tick.1, word_A_with_the_knock_before_the_second_tick.2]
    decide
  · simp only [word_B_with_the_knock_before_the_fourth_tick.1, word_B_with_the_knock_before_the_fourth_tick.2]
    decide

end APFOne.HeldPlace

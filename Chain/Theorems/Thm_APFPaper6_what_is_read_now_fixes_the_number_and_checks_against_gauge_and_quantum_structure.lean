/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_what_is_read_now_fixes_the_number_and_checks_against_gauge_and_quantum_structure
title: Where what is read of a collection now fixes every later count, two collections hold one number exactly when they count the same now; and six checks of today's sentences against gauge and quantum structure: reading against other fixed ways turns every number by one unit, a step's number changes with how numbers are written at its two ends while a round trip's does not, what two ways with the same ends count together does not, a common turn changes no count, and the mirror keeps every count
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 14:11 HST, to this seat's question "Do you hold that what a count reads
 of a way now fixes everything a later count will read of it?": "Yes, let’s record that then check to
 make sure all of our changes are aligned with gauge and quantum structure"
 (RULING_what_a_count_reads_of_a_way_now_fixes_everything_a_later_count_will_read_of_it_2026-11-20).
 His yeses of 13:52 and 14:04 HST on what a number is. Passes 111 to 115 of this seat.
consumes_inputs: none.
statement: C, W, meet, num, the stretches T and go are as in pass 115; hexactL is the ruled sentence
 as typed there. THE NEW RULED SENTENCE AS TYPED (hnow): two collections that count the same now with
 every collection beyond what each counts alone count the same with every collection after every
 stretch.
 (where_what_is_read_now_fixes_every_later_count_one_number_iff_the_same_counts_now) from hexactL,
 hnow and a stretch that does nothing: two collections hold one number exactly when they count the
 same now. That is the sentence of pass 114, in full.
 (the_world_with_a_part_read_only_later_does_not_meet_it) the control world of pass 115 breaks hnow.
 CHECKS, ordinary arithmetic of pairs of whole numbers; a unit is a pair whose two squares total one.
 (reading_against_ways_a_quarter_turn_on_turns_every_number_a_quarter_turn_back) if the two parts
 are read against two other fixed collections, which read as the second of the old two and as the
 reverse of the first, every number is the product of (0, -1) with what it was.
 (writing_numbers_anew_at_both_ends_changes_a_steps_number_by_the_two_units) if numbers at a step's
 start are written anew as the product with a unit g, and at its end with a unit h, a step with number
 k has number h k times the mirror of g.
 (the_number_of_a_round_trip_does_not_depend_on_how_numbers_are_written) with one unit at both ends
 the step's number is unchanged.
 (what_two_ways_with_the_same_ends_count_together_does_not_depend_on_how_numbers_are_written) for two
 steps with the same ends, the sum of the products of the parts of what they carry one number to is
 unchanged.
 (turning_every_way_together_by_one_unit_changes_no_count) where the count of two that meet is the
 two squares of their summed number.
 (the_mirror_keeps_every_count_and_what_two_count_together) the mirror of pass 111 keeps the two
 squares of every summed number.
reading: with his yes of 14:11 HST the two typings of what a number is, of passes 114 and 115, agree.
 A number as this seat writes it is read against two fixed ways, and that choice is of the kind gauge
 structure leaves free: changing it changes numbers and steps' numbers and no count. Keeping every
 count does not tell a step from its mirror image; his yes of 13:28 HST on the quarter turn does.
not_claimed: that hnow holds of one of two things that are tied: it is read of one thing's ways only.
 That there is a field, or that the turn can differ from place to place and be made up for on the
 steps: nothing here builds one. That units other than the four quarter turns exist in whole numbers.
 That a count is a chance. That the count is the two squares of the number: used in the last two
 checks as a condition of the arithmetic. Born.
-/
import Theorems.Thm_APFPaper6_a_number_is_what_counts_now_and_later_can_read_and_every_step_carries_by_the_number_alone

set_option autoImplicit false
namespace APFPaper6.TurnRule

universe u v w

/-- Where what is read now fixes every later count, two collections hold one number exactly when
they count the same now. -/
theorem where_what_is_read_now_fixes_every_later_count_one_number_iff_the_same_counts_now
    {C : Type u} {N : Type v} {T : Type w}
    (W : C → ℤ) (num : C → N) (meet : C → C → C) (go : T → C → C) (t0 : T)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (ht0 : ∀ c : C, go t0 c = c)
    (hnow : ∀ c d : C, (∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e) →
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e) :
    ∀ c d : C, num c = num d ↔
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e := by
  intro c d
  constructor
  · exact one_number_gives_the_same_counts_now W num meet go t0 hexactL ht0 c d
  · intro h
    exact (hexactL c d).mpr (hnow c d h)

/-- The control world of pass 115 does not meet the new ruled sentence: two collections count the
same now with every collection, and after one step they do not. -/
theorem the_world_with_a_part_read_only_later_does_not_meet_it :
    ∃ (W : ℤ × ℤ × ℤ → ℤ) (meet : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
      (go : ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ),
      (∀ a b c : ℤ × ℤ × ℤ, W (meet (meet a b) c) =
          W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
        ∃ c d : ℤ × ℤ × ℤ,
          (∀ e : ℤ × ℤ × ℤ, W (meet c e) - W c - W e = W (meet d e) - W d - W e) ∧
            ∃ (t : ℤ) (e : ℤ × ℤ × ℤ), W (meet (go t c) e) - W (go t c) - W e ≠
              W (meet (go t d) e) - W (go t d) - W e := by
  refine ⟨fun z => z.1 ^ 2 + z.2.1 ^ 2,
    fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2),
    fun t z => (z.1 + t * z.2.2, z.2.1, z.2.2), ?_, (0, 0, 0), (0, 0, 1), ?_, 1, (1, 0, 0), ?_⟩
  · intro a b c
    dsimp only
    ring
  · intro e
    rfl
  · norm_num

/-- Reading the two parts against two other fixed collections, a quarter turn on from the old two,
turns every number a quarter turn back. No count changes. -/
theorem reading_against_ways_a_quarter_turn_on_turns_every_number_a_quarter_turn_back {C : Type u}
    (W : C → ℤ) (num num' : C → ℤ × ℤ) (meet : C → C → C) (e1 e2 e1' e2' : C)
    (hread1 : ∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1)
    (hread2 : ∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2)
    (hread1' : ∀ c : C, W (meet c e1') - W c - W e1' = 2 * (num' c).1)
    (hread2' : ∀ c : C, W (meet c e2') - W c - W e2' = 2 * (num' c).2)
    (h1 : ∀ c : C, W (meet c e1') - W c - W e1' = W (meet c e2) - W c - W e2)
    (h2 : ∀ c : C, W (meet c e2') - W c - W e2' = -(W (meet c e1) - W c - W e1)) :
    ∀ c : C, num' c = gmul (0, -1) (num c) := by
  intro c
  unfold gmul
  apply Prod.ext
  · dsimp only
    have a1 := hread1' c
    have a2 := hread2 c
    have a3 := h1 c
    linarith
  · dsimp only
    have a1 := hread2' c
    have a2 := hread1 c
    have a3 := h2 c
    linarith

/-- If numbers at a step's start are written anew as the product with a unit g, and at its end as
the product with h, a step with number k has number h k times the mirror of g. -/
theorem writing_numbers_anew_at_both_ends_changes_a_steps_number_by_the_two_units
    (g h k z : ℤ × ℤ) (hg : g.1 ^ 2 + g.2 ^ 2 = 1) :
    gmul (gmul h (gmul k (gconj g))) (gmul g z) = gmul h (gmul k z) := by
  unfold gmul gconj
  apply Prod.ext
  · dsimp only
    have h2 : (g.1 ^ 2 + g.2 ^ 2) *
        (h.1 * (k.1 * z.1 - k.2 * z.2) - h.2 * (k.1 * z.2 + k.2 * z.1)) =
        h.1 * (k.1 * z.1 - k.2 * z.2) - h.2 * (k.1 * z.2 + k.2 * z.1) := by rw [hg, one_mul]
    linarith
  · dsimp only
    have h2 : (g.1 ^ 2 + g.2 ^ 2) *
        (h.1 * (k.1 * z.2 + k.2 * z.1) + h.2 * (k.1 * z.1 - k.2 * z.2)) =
        h.1 * (k.1 * z.2 + k.2 * z.1) + h.2 * (k.1 * z.1 - k.2 * z.2) := by rw [hg, one_mul]
    linarith

/-- The number of a round trip does not depend on how numbers are written. -/
theorem the_number_of_a_round_trip_does_not_depend_on_how_numbers_are_written
    (g k : ℤ × ℤ) (hg : g.1 ^ 2 + g.2 ^ 2 = 1) :
    gmul g (gmul k (gconj g)) = k := by
  unfold gmul gconj
  apply Prod.ext
  · dsimp only
    have h2 : (g.1 ^ 2 + g.2 ^ 2) * k.1 = k.1 := by rw [hg, one_mul]
    linarith
  · dsimp only
    have h2 : (g.1 ^ 2 + g.2 ^ 2) * k.2 = k.2 := by rw [hg, one_mul]
    linarith

/-- What two steps with the same ends carry one number to: the sum of the products of the parts
does not depend on how numbers are written at either end. -/
theorem what_two_ways_with_the_same_ends_count_together_does_not_depend_on_how_numbers_are_written
    (g h k1 k2 z : ℤ × ℤ) (hg : g.1 ^ 2 + g.2 ^ 2 = 1) (hh : h.1 ^ 2 + h.2 ^ 2 = 1) :
    (gmul (gmul h (gmul k1 (gconj g))) (gmul g z)).1 *
          (gmul (gmul h (gmul k2 (gconj g))) (gmul g z)).1 +
        (gmul (gmul h (gmul k1 (gconj g))) (gmul g z)).2 *
          (gmul (gmul h (gmul k2 (gconj g))) (gmul g z)).2 =
      (gmul k1 z).1 * (gmul k2 z).1 + (gmul k1 z).2 * (gmul k2 z).2 := by
  rw [writing_numbers_anew_at_both_ends_changes_a_steps_number_by_the_two_units g h k1 z hg,
    writing_numbers_anew_at_both_ends_changes_a_steps_number_by_the_two_units g h k2 z hg]
  unfold gmul
  dsimp only
  have h2 : (h.1 ^ 2 + h.2 ^ 2) *
      ((k1.1 * z.1 - k1.2 * z.2) * (k2.1 * z.1 - k2.2 * z.2) +
        (k1.1 * z.2 + k1.2 * z.1) * (k2.1 * z.2 + k2.2 * z.1)) =
      (k1.1 * z.1 - k1.2 * z.2) * (k2.1 * z.1 - k2.2 * z.2) +
        (k1.1 * z.2 + k1.2 * z.1) * (k2.1 * z.2 + k2.2 * z.1) := by rw [hh, one_mul]
  linarith

/-- Turning both of two ways that meet by one unit changes what they count together not at all,
where the count is the two squares of the summed number. -/
theorem turning_every_way_together_by_one_unit_changes_no_count
    (g a b : ℤ × ℤ) (hg : g.1 ^ 2 + g.2 ^ 2 = 1) :
    ((gmul g a).1 + (gmul g b).1) ^ 2 + ((gmul g a).2 + (gmul g b).2) ^ 2 =
      (a.1 + b.1) ^ 2 + (a.2 + b.2) ^ 2 := by
  unfold gmul
  dsimp only
  have h2 : (g.1 ^ 2 + g.2 ^ 2) * ((a.1 + b.1) ^ 2 + (a.2 + b.2) ^ 2) =
      (a.1 + b.1) ^ 2 + (a.2 + b.2) ^ 2 := by rw [hg, one_mul]
  linarith

/-- The mirror keeps the two squares of every summed number. So keeping every count does not tell
a step from its mirror image. -/
theorem the_mirror_keeps_every_count_and_what_two_count_together (a b : ℤ × ℤ) :
    ((gconj a).1 + (gconj b).1) ^ 2 + ((gconj a).2 + (gconj b).2) ^ 2 =
      (a.1 + b.1) ^ 2 + (a.2 + b.2) ^ 2 := by
  unfold gconj
  dsimp only
  ring

end APFPaper6.TurnRule

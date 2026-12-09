/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_numbers_add_where_ways_meet_from_what_is_counted_one_and_two_at_a_time
title: Where what is counted takes collections of ways one and two at a time, what two collections count together beyond what each counts alone adds over the parts of either; so if the two parts of a collection's number are what it counts with two fixed collections beyond what each counts alone, numbers add where ways meet, and with the conditions of pass 112 one record multiplies every number by one number
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-19 09:43 HST, to the pull-back seat's question "Where ways that keep no record
 meet, is what is counted made up of the ways one at a time and two at a time, with nothing further for
 three or more together, yes or no?": "yes"
 (RULING_where_ways_that_keep_no_record_meet_what_is_counted_is_the_ways_one_at_a_time_and_two_at_a_time_2026-11-19,
 the pull-back seat's record). His approval of 2026-11-20 13:10 HST of "Numbers multiply along a way and
 add where ways meet." His ruling of 2026-11-19 13:31 HST that a way holds one two-part number and
 nothing more. His word of 2026-11-20 13:40 HST: "Save local and keep pushing".
 Thm_APFPaper6_numbers_multiply_along_a_way_from_adding_where_ways_meet_and_the_quarter_turn (pass 112).
 The pull-back seat's pass 144 (Thm_APFB07_a_count_of_pairs_and_nothing_more, theorem
 pairs_only_iff_the_pair_term_adds) says the first theorem here in that seat's own setting; that file
 was NOT read by this seat, only that seat's account of it.
consumes_inputs: none.
statement: C is any type of collections of ways; W gives the whole number a collection counts; meet
 joins two collections. THE RULED SENTENCE AS TYPED (hpairs): three collections together count what the
 three pairs count, less what the three count alone. So nothing further for three.
 (counted_one_and_two_at_a_time_iff_what_two_count_together_adds) hpairs says exactly this: what two
 collections count together, beyond what each counts alone, adds over the parts of either.
 (no_count_in_any_meeting_tells_two_collections_apart_iff_one_count_and_one_reading) where meeting the
 empty collection changes no count: no count in any meeting tells two collections apart exactly when
 they count the same alone and count the same with every collection beyond what each counts alone. Uses
 no hpairs.
 (numbers_add_where_ways_meet_from_what_is_counted) TWO CONDITIONS MORE (hread1, hread2): twice the
 first part of a collection's number is what it counts with a fixed collection e1 beyond what each
 counts alone, and twice the second part likewise with e2. Then the number of two collections that meet
 is the sum of their numbers: the hmeet of pass 112.
 (with_nothing_more_no_count_tells_apart_iff_one_count_and_one_number) ONE CONDITION MORE (hmore): two
 collections with one number count the same with every collection beyond what each counts alone. Then no
 count in any meeting tells two collections apart exactly when they have one count and one number.
 (one_record_multiplies_every_number_by_one_number_from_what_is_counted) with hway, hnum, hall and the
 quarter turn of pass 112, hmeet is no longer a condition: one record multiplies every number by one
 number.
 (the_conditions_on_what_is_counted_can_be_met_together) all of them hold for pairs of whole numbers
 met by adding, counted by the two squares of the parts, with the number the pair itself.
 (where_numbers_add_and_the_count_is_the_two_squares_the_conditions_hold) THE OTHER WAY ROUND: where
 numbers add where collections meet, the count is the two squares of the number, and two collections
 hold (1, 0) and (0, 1), then hpairs, hread1, hread2 and hmore all hold. So with that count, "add where
 ways meet" and "counted one and two at a time, with the two parts what is read" say the same.
 (the_conditions_of_the_whole_chain_can_be_met_together) every condition of the chain, with the record
 multiplying by any one number, holds in one world of pairs of whole numbers.
 CONTROLS. (a_count_of_ways_one_at_a_time_is_of_this_kind_and_reads_no_number) a count that only adds
 meets hpairs and two collections count nothing together beyond apart: hpairs alone gives no number.
 (with_a_term_for_three_together_what_two_count_together_does_not_add) the cube of a whole number,
 met by adding, breaks the adding. (two_parts_read_are_not_everything_without_nothing_more) with three
 squares, two collections have one count and one pair of parts read and a meeting tells them apart: hmore
 is not given by the rest.
reading: "add where ways meet" follows from his ruling on what is counted, given that the two parts of a
 way's number are what counts read of it against two fixed ways. That given is this seat's, NOT RULED.
not_claimed: that the two parts of a number are what is read against two fixed collections (hread1,
 hread2): CONDITIONS, this seat's wording, NOT RULED and not derived. That two parts are all there is
 (hmore): his ruling of 2026-11-19 13:31 HST is of a way at a place with three directions; hmore is this
 seat's typing of "and nothing more" for counts and NOT RULED in this form. That the count of a
 collection is the two squares of its number: not used and not derived here. That hpairs said of
 collections is what he ruled of ways: this seat's typing. hway, hnum, hall: as in pass 112. Which ways
 meet. A chance. Born.
-/
import Theorems.Thm_APFPaper6_numbers_multiply_along_a_way_from_adding_where_ways_meet_and_the_quarter_turn

set_option autoImplicit false
namespace APFPaper6.TurnRule

universe u

/-- Counting collections one and two at a time, with nothing further for three, says exactly that
what two collections count together beyond what each counts alone adds over the parts of either. -/
theorem counted_one_and_two_at_a_time_iff_what_two_count_together_adds {C : Type u}
    (W : C → ℤ) (meet : C → C → C) :
    (∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ↔
      (∀ a b c : C, W (meet (meet a b) c) - W (meet a b) - W c =
        (W (meet a c) - W a - W c) + (W (meet b c) - W b - W c)) := by
  constructor
  · intro h a b c
    have h1 := h a b c
    linarith
  · intro h a b c
    have h1 := h a b c
    linarith

/-- Where meeting the empty collection changes no count: no count in any meeting tells two
collections apart exactly when they count the same alone and count the same with every collection
beyond what each counts alone. -/
theorem no_count_in_any_meeting_tells_two_collections_apart_iff_one_count_and_one_reading
    {C : Type u} (W : C → ℤ) (meet : C → C → C) (nil : C)
    (hnil : ∀ c : C, W (meet c nil) = W c) (c d : C) :
    (∀ e : C, W (meet c e) = W (meet d e)) ↔
      (W c = W d ∧ ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e) := by
  constructor
  · intro h
    have h0 : W c = W d := by
      have h1 := h nil
      rwa [hnil, hnil] at h1
    exact ⟨h0, fun e => by rw [h e, h0]⟩
  · rintro ⟨h0, h1⟩ e
    have h2 := h1 e
    linarith

/-- If the two parts of a collection's number are what it counts with two fixed collections beyond
what each counts alone, numbers add where collections meet. -/
theorem numbers_add_where_ways_meet_from_what_is_counted {C : Type u}
    (W : C → ℤ) (num : C → ℤ × ℤ) (meet : C → C → C) (e1 e2 : C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hread1 : ∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1)
    (hread2 : ∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2) :
    ∀ c d : C, num (meet c d) = ((num c).1 + (num d).1, (num c).2 + (num d).2) := by
  intro c d
  apply Prod.ext
  · show (num (meet c d)).1 = (num c).1 + (num d).1
    have h := hpairs c d e1
    have h1 := hread1 (meet c d)
    have h2 := hread1 c
    have h3 := hread1 d
    linarith
  · show (num (meet c d)).2 = (num c).2 + (num d).2
    have h := hpairs c d e2
    have h1 := hread2 (meet c d)
    have h2 := hread2 c
    have h3 := hread2 d
    linarith

/-- With nothing more than the two parts: no count in any meeting tells two collections apart
exactly when they have one count and one number. -/
theorem with_nothing_more_no_count_tells_apart_iff_one_count_and_one_number {C : Type u}
    (W : C → ℤ) (num : C → ℤ × ℤ) (meet : C → C → C) (nil e1 e2 : C)
    (hnil : ∀ c : C, W (meet c nil) = W c)
    (hread1 : ∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1)
    (hread2 : ∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2)
    (hmore : ∀ c d : C, num c = num d →
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e) (c d : C) :
    (∀ e : C, W (meet c e) = W (meet d e)) ↔ (W c = W d ∧ num c = num d) := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ :=
      (no_count_in_any_meeting_tells_two_collections_apart_iff_one_count_and_one_reading W meet nil
        hnil c d).mp h
    refine ⟨h0, Prod.ext ?_ ?_⟩
    · have h2 := h1 e1
      have h3 := hread1 c
      have h4 := hread1 d
      linarith
    · have h2 := h1 e2
      have h3 := hread2 c
      have h4 := hread2 d
      linarith
  · rintro ⟨h0, hn⟩ e
    have h2 := hmore c d hn e
    linarith

/-- The theorem of pass 112 with "add where ways meet" no longer a condition: it comes from what is
counted and the two readings. -/
theorem one_record_multiplies_every_number_by_one_number_from_what_is_counted {C : Type u}
    (W : C → ℤ) (num : C → ℤ × ℤ) (meet : C → C → C) (carry : C → C) (f : ℤ × ℤ → ℤ × ℤ)
    (e1 e2 : C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hread1 : ∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1)
    (hread2 : ∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2)
    (hway : ∀ c d : C, carry (meet c d) = meet (carry c) (carry d))
    (hnum : ∀ c : C, num (carry c) = f (num c))
    (hall : ∀ z : ℤ × ℤ, ∃ c : C, num c = z)
    (hturn : ∀ x : ℤ × ℤ, f (gmul (0, 1) x) = gmul (0, 1) (f x)) :
    ∀ c : C, num (carry c) = gmul (f (1, 0)) (num c) :=
  one_record_multiplies_every_number_by_one_number num meet carry f
    (numbers_add_where_ways_meet_from_what_is_counted W num meet e1 e2 hpairs hread1 hread2)
    hway hnum hall hturn

/-- The conditions can be met together: pairs of whole numbers, met by adding, counted by the two
squares of the parts, with the number the pair itself. -/
theorem the_conditions_on_what_is_counted_can_be_met_together :
    ∃ (W : ℤ × ℤ → ℤ) (num : ℤ × ℤ → ℤ × ℤ) (meet : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ) (nil e1 e2 : ℤ × ℤ),
      (∀ a b c : ℤ × ℤ, W (meet (meet a b) c) =
          W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
        (∀ c : ℤ × ℤ, W (meet c nil) = W c) ∧
        (∀ c : ℤ × ℤ, W (meet c e1) - W c - W e1 = 2 * (num c).1) ∧
        (∀ c : ℤ × ℤ, W (meet c e2) - W c - W e2 = 2 * (num c).2) ∧
        (∀ c d : ℤ × ℤ, num c = num d →
          ∀ e : ℤ × ℤ, W (meet c e) - W c - W e = W (meet d e) - W d - W e) ∧
        (∀ z : ℤ × ℤ, ∃ c : ℤ × ℤ, num c = z) ∧
        (∀ z : ℤ × ℤ, W z = (num z).1 ^ 2 + (num z).2 ^ 2) := by
  refine ⟨fun z => z.1 ^ 2 + z.2 ^ 2, fun z => z, fun c d => (c.1 + d.1, c.2 + d.2), (0, 0),
    (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c d h e
    dsimp only at h
    rw [h]
  · intro z
    exact ⟨z, rfl⟩
  · intro z
    rfl

/-- The other way round: where numbers add where collections meet and the count is the two squares
of the number, counting is one and two at a time, the two parts are what is read against a
collection holding (1, 0) and one holding (0, 1), and there is nothing more. -/
theorem where_numbers_add_and_the_count_is_the_two_squares_the_conditions_hold {C : Type u}
    (W : C → ℤ) (num : C → ℤ × ℤ) (meet : C → C → C) (e1 e2 : C)
    (hmeet : ∀ c d : C, num (meet c d) = ((num c).1 + (num d).1, (num c).2 + (num d).2))
    (hW : ∀ c : C, W c = (num c).1 ^ 2 + (num c).2 ^ 2)
    (h1 : num e1 = (1, 0)) (h2 : num e2 = (0, 1)) :
    (∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
      (∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1) ∧
      (∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2) ∧
      (∀ c d : C, num c = num d →
        ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e) := by
  refine ⟨fun a b c => ?_, fun c => ?_, fun c => ?_, fun c d h e => ?_⟩
  · simp only [hW, hmeet]
    ring
  · simp only [hW, hmeet, h1]
    ring
  · simp only [hW, hmeet, h2]
    ring
  · simp only [hW, hmeet, h]

/-- Every condition of the chain can be met together, with the record multiplying by any one
number k: pairs of whole numbers, met by adding, counted by the two squares, carried by the product
with k. -/
theorem the_conditions_of_the_whole_chain_can_be_met_together (k : ℤ × ℤ) :
    ∃ (W : ℤ × ℤ → ℤ) (num : ℤ × ℤ → ℤ × ℤ) (meet : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ)
      (carry : ℤ × ℤ → ℤ × ℤ) (f : ℤ × ℤ → ℤ × ℤ) (e1 e2 : ℤ × ℤ),
      (∀ a b c : ℤ × ℤ, W (meet (meet a b) c) =
          W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
        (∀ c : ℤ × ℤ, W (meet c e1) - W c - W e1 = 2 * (num c).1) ∧
        (∀ c : ℤ × ℤ, W (meet c e2) - W c - W e2 = 2 * (num c).2) ∧
        (∀ c d : ℤ × ℤ, carry (meet c d) = meet (carry c) (carry d)) ∧
        (∀ c : ℤ × ℤ, num (carry c) = f (num c)) ∧
        (∀ z : ℤ × ℤ, ∃ c : ℤ × ℤ, num c = z) ∧
        (∀ x : ℤ × ℤ, f (gmul (0, 1) x) = gmul (0, 1) (f x)) ∧
        f (1, 0) = k := by
  refine ⟨fun z => z.1 ^ 2 + z.2 ^ 2, fun z => z, fun c d => (c.1 + d.1, c.2 + d.2), gmul k,
    gmul k, (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c d
    exact (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn k).1 c d
  · intro c
    rfl
  · intro z
    exact ⟨z, rfl⟩
  · exact (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn k).2
  · unfold gmul
    apply Prod.ext <;> dsimp only <;> ring

/-- Control: a count that only adds is of this kind, and two collections count nothing together
beyond what each counts alone. So counting one and two at a time gives no number by itself. -/
theorem a_count_of_ways_one_at_a_time_is_of_this_kind_and_reads_no_number {C : Type u}
    (W : C → ℤ) (meet : C → C → C) (hone : ∀ a b : C, W (meet a b) = W a + W b) :
    (∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
      (∀ c e : C, W (meet c e) - W c - W e = 0) := by
  refine ⟨fun a b c => ?_, fun c e => ?_⟩
  · rw [hone (meet a b) c, hone a b, hone a c, hone b c]
    ring
  · rw [hone]
    ring

/-- Control: with a term for three together, what two count together does not add. -/
theorem with_a_term_for_three_together_what_two_count_together_does_not_add :
    ∃ (W : ℤ → ℤ) (meet : ℤ → ℤ → ℤ),
      ¬ (∀ a b c : ℤ, W (meet (meet a b) c) - W (meet a b) - W c =
          (W (meet a c) - W a - W c) + (W (meet b c) - W b - W c)) := by
  refine ⟨fun n => n ^ 3, fun a b => a + b, ?_⟩
  intro h
  have h1 := h 1 1 1
  norm_num at h1

/-- Control: two parts read against two fixed collections are not everything. With three squares,
two collections have one count and the same two parts read, and a meeting tells them apart. -/
theorem two_parts_read_are_not_everything_without_nothing_more :
    ∃ (W : ℤ × ℤ × ℤ → ℤ) (meet : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
      (e1 e2 c d e : ℤ × ℤ × ℤ),
      (∀ a b k : ℤ × ℤ × ℤ, W (meet (meet a b) k) =
          W (meet a b) + W (meet a k) + W (meet b k) - W a - W b - W k) ∧
        W c = W d ∧
        W (meet c e1) - W c - W e1 = W (meet d e1) - W d - W e1 ∧
        W (meet c e2) - W c - W e2 = W (meet d e2) - W d - W e2 ∧
        W (meet c e) ≠ W (meet d e) := by
  refine ⟨fun z => z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2,
    fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2),
    (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, -1), (0, 0, 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b k
    dsimp only
    ring
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end APFPaper6.TurnRule

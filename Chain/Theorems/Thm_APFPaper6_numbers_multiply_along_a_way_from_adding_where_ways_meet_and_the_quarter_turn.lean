/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_numbers_multiply_along_a_way_from_adding_where_ways_meet_and_the_quarter_turn
title: Where collections of ways add their numbers where they meet, are carried on way by way, and are carried on by their number alone, and carrying goes with the quarter turn, one record multiplies every number by one number, and two records multiply by the product of their two
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Thm_APFPaper6_a_carrying_that_adds_and_goes_with_the_quarter_turn_is_multiplying_by_one_number
 (pass 111). The author, 2026-11-20 13:28 HST: "Yes and yes"; the second yes answers "Does a way's
 carrying go with the quarter turn?"
 (RULING_after_a_gain_the_other_side_cannot_be_gained_and_a_ways_carrying_goes_with_the_quarter_turn_2026-11-20).
 His approval of 13:10 HST of "Numbers multiply along a way and add where ways meet." His ruling of
 2026-11-19 13:31 HST that a way holds one two-part number and nothing more.
consumes_inputs: none.
statement: C is any type of collections of ways; num gives the number a collection holds; meet joins
 two collections; carry carries a collection on by one record; f is what the record does to numbers.
 FOUR CONDITIONS. (hmeet) the number of two collections that meet is the sum of their numbers: "add
 where ways meet". (hway) two collections that meet, carried on, are the two carried on and then met.
 (hnum) what a collection holds after the record is f of what it held: it is carried on by its number
 alone. (hall) every pair of whole numbers is held by some collection.
 (carrying_adds_where_ways_meet_and_are_carried_on_way_by_way) then f adds.
 (one_record_multiplies_every_number_by_one_number) if also f goes with the quarter turn, every
 collection's number after the record is the product of f (1, 0) with its number before.
 (two_records_along_a_way_multiply_their_numbers) two such records, one after the other, multiply by
 the product of their two numbers. (multiplying_by_a_number_meets_the_conditions) the conditions can
 all be met: pairs of whole numbers themselves, met by adding and carried by the product with any pair.
reading: with the author's yes of 13:28 HST on the quarter turn, the first half of his approved sentence
 follows from its second half and three conditions. Two of the three say what a collection of ways
 carried on is. The third, carried on by the number alone, is his "and nothing more" of 2026-11-19
 13:31 HST as this seat reads it.
not_claimed: that numbers add where ways meet: NOT DERIVED, here or anywhere. That every pair of whole
 numbers is held by some collection (hall): a CONDITION, supplied. That hnum is what "and nothing more"
 means: this seat's reading, NOT RULED. That what a way holds is a pair of whole numbers. Which number
 a record multiplies by: nothing here fixes it; the turn rule's numbers are from passes 60 to 67 and
 pass 111. Anything about what is counted, a chance, or Born.
-/
import Theorems.Thm_APFPaper6_a_carrying_that_adds_and_goes_with_the_quarter_turn_is_multiplying_by_one_number

set_option autoImplicit false
namespace APFPaper6.TurnRule

universe u

/-- Where collections add where they meet, are carried on way by way, and are carried on by their
number alone, what the record does to numbers adds. -/
theorem carrying_adds_where_ways_meet_and_are_carried_on_way_by_way {C : Type u}
    (num : C → ℤ × ℤ) (meet : C → C → C) (carry : C → C) (f : ℤ × ℤ → ℤ × ℤ)
    (hmeet : ∀ c d : C, num (meet c d) = ((num c).1 + (num d).1, (num c).2 + (num d).2))
    (hway : ∀ c d : C, carry (meet c d) = meet (carry c) (carry d))
    (hnum : ∀ c : C, num (carry c) = f (num c))
    (hall : ∀ z : ℤ × ℤ, ∃ c : C, num c = z) :
    ∀ x y : ℤ × ℤ, f (x.1 + y.1, x.2 + y.2) = ((f x).1 + (f y).1, (f x).2 + (f y).2) := by
  intro x y
  obtain ⟨c, hc⟩ := hall x
  obtain ⟨d, hd⟩ := hall y
  have h := hnum (meet c d)
  rw [hway, hmeet, hmeet, hnum, hnum, hc, hd] at h
  exact h.symm

/-- With the quarter turn, one record multiplies every number by one number. -/
theorem one_record_multiplies_every_number_by_one_number {C : Type u}
    (num : C → ℤ × ℤ) (meet : C → C → C) (carry : C → C) (f : ℤ × ℤ → ℤ × ℤ)
    (hmeet : ∀ c d : C, num (meet c d) = ((num c).1 + (num d).1, (num c).2 + (num d).2))
    (hway : ∀ c d : C, carry (meet c d) = meet (carry c) (carry d))
    (hnum : ∀ c : C, num (carry c) = f (num c))
    (hall : ∀ z : ℤ × ℤ, ∃ c : C, num c = z)
    (hturn : ∀ x : ℤ × ℤ, f (gmul (0, 1) x) = gmul (0, 1) (f x)) :
    ∀ c : C, num (carry c) = gmul (f (1, 0)) (num c) := by
  intro c
  rw [hnum]
  exact a_carrying_that_adds_and_goes_with_the_quarter_turn_is_multiplying_by_one_number f
    (carrying_adds_where_ways_meet_and_are_carried_on_way_by_way num meet carry f hmeet hway hnum
      hall) hturn (num c)

/-- Two records, one after the other, multiply by the product of their two numbers. -/
theorem two_records_along_a_way_multiply_their_numbers {C : Type u}
    (num : C → ℤ × ℤ) (meet : C → C → C) (carry1 carry2 : C → C) (f1 f2 : ℤ × ℤ → ℤ × ℤ)
    (hmeet : ∀ c d : C, num (meet c d) = ((num c).1 + (num d).1, (num c).2 + (num d).2))
    (hway1 : ∀ c d : C, carry1 (meet c d) = meet (carry1 c) (carry1 d))
    (hnum1 : ∀ c : C, num (carry1 c) = f1 (num c))
    (hway2 : ∀ c d : C, carry2 (meet c d) = meet (carry2 c) (carry2 d))
    (hnum2 : ∀ c : C, num (carry2 c) = f2 (num c))
    (hall : ∀ z : ℤ × ℤ, ∃ c : C, num c = z)
    (hturn1 : ∀ x : ℤ × ℤ, f1 (gmul (0, 1) x) = gmul (0, 1) (f1 x))
    (hturn2 : ∀ x : ℤ × ℤ, f2 (gmul (0, 1) x) = gmul (0, 1) (f2 x)) :
    ∀ c : C, num (carry2 (carry1 c)) = gmul (gmul (f2 (1, 0)) (f1 (1, 0))) (num c) := by
  intro c
  rw [one_record_multiplies_every_number_by_one_number num meet carry2 f2 hmeet hway2 hnum2 hall
      hturn2 (carry1 c),
    one_record_multiplies_every_number_by_one_number num meet carry1 f1 hmeet hway1 hnum1 hall
      hturn1 c]
  unfold gmul
  apply Prod.ext <;> dsimp only <;> ring

/-- The conditions can all be met: pairs of whole numbers, met by adding, carried by the product
with any one pair. -/
theorem multiplying_by_a_number_meets_the_conditions (k : ℤ × ℤ) :
    (∀ c d : ℤ × ℤ, (fun z : ℤ × ℤ => z) (c.1 + d.1, c.2 + d.2) =
        (((fun z : ℤ × ℤ => z) c).1 + ((fun z : ℤ × ℤ => z) d).1,
          ((fun z : ℤ × ℤ => z) c).2 + ((fun z : ℤ × ℤ => z) d).2)) ∧
      (∀ c d : ℤ × ℤ, gmul k (c.1 + d.1, c.2 + d.2) =
        ((gmul k c).1 + (gmul k d).1, (gmul k c).2 + (gmul k d).2)) ∧
      (∀ z : ℤ × ℤ, ∃ c : ℤ × ℤ, (fun w : ℤ × ℤ => w) c = z) ∧
      (∀ x : ℤ × ℤ, gmul k (gmul (0, 1) x) = gmul (0, 1) (gmul k x)) := by
  refine ⟨fun _ _ => rfl, (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn k).1,
    fun z => ⟨z, rfl⟩, (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn k).2⟩

end APFPaper6.TurnRule

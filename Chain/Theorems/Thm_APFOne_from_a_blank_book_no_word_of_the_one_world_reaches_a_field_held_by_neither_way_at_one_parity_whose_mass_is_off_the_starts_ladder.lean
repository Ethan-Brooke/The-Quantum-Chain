/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 345, 2026-12-02; not gated, not reviewed)
name: APFOne_from_a_blank_book_no_word_of_the_one_world_reaches_a_field_held_by_neither_way_at_one_parity_whose_mass_is_off_the_starts_ladder
title: From a blank book, no word of the one world reaches a field held by neither way at one parity whose
 mass is off the start's ladder
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 14:04 Pacific: "Proceed". This seat's answer of 13:52: what
 remains of the contact is whether a word that supplies the coin while keeping the remainder on both owners
 exists. Seeker's note of 13:30: "A word acting solely on the raw owner cannot give that remainder". The two
 theorem files of passes 343 and 344.
status: PROVED, from the files named, under the hypotheses each theorem states.
statement: in words.
 1. (book_blank_on_the_ladder_or_held_by_one_way) For every word of the one world from x to y, where x's grid
    book is blank and x's field is sparse: either y's book is blank, y's field is sparse and its mass is 2 to
    some power times x's; or y's field is held by one way at places of one parity.
 2. (no_word_reaches_a_mixed_field_off_the_ladder) So if a field T is held by neither way at one parity, and
    its mass is no power of 2 times the mass of x's field, then no word of the one world, whatever it draws in
    the grid's book and whatever it does to the marks, takes x to a state whose field is T.
 3. (not_oneWay_of_two) A field that is not nought at two pairs of places, whose first places differ in parity
    and whose second places differ in parity, is held by neither way at one parity.
note: What it shows. In the one world a field can lose part of its mass only through a making, and a making
 leaves the field held by one way at one parity for good. A field with parts at places of both parities for
 both ways, and a mass off the ladder, is out of every word's reach. Beside the tree, Seeker's remainder of
 the arrival meets both hypotheses (mass 240 against 256 and 32; parts at places of both parities for both
 ways); see this pass's NOTE and its check file. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Theorems.Thm_APFSeeker_a_word_of_the_one_world_that_ends_with_the_grid_book_blank_leaves_the_fields_mass_a_power_of_two_times_what_it_was_carried_from_Seekers_tree
import Theorems.Thm_APFOne_every_word_of_the_one_world_leaves_the_grid_book_as_it_was_or_the_field_held_by_one_way_at_places_of_one_parity

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.OneParity

open APFOne.Seeker.RawSelector (mass Sparse blank_word)

/-- **Along a word from a blank book: on the ladder with the book blank, or held by one way at one parity.** -/
theorem book_blank_on_the_ladder_or_held_by_one_way {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (go : Executes step w x y) (blank : ∀ i, x.1.1 i = false) (H : Sparse x.1.2) :
    ((∀ i, y.1.1 i = false) ∧ Sparse y.1.2 ∧ ∃ n : ℕ, mass y.1.2 = 2 ^ n * mass x.1.2) ∨ OneWay y.1.2 := by
  rcases word_book_or_oneWay w x y go with hb | ho
  · have by_ : ∀ i, y.1.1 i = false := fun i => by rw [hb]; exact blank i
    obtain ⟨Hy, n, hn⟩ := blank_word w x y go by_ H
    exact Or.inl ⟨by_, Hy, n, hn⟩
  · exact Or.inr ho

/-- **No word reaches a field held by neither way at one parity whose mass is off the ladder.** -/
theorem no_word_reaches_a_mixed_field_off_the_ladder {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (go : Executes step w x y) (blank : ∀ i, x.1.1 i = false) (H : Sparse x.1.2)
    (T : JField) (mixed : ¬ OneWay T) (off : ∀ n : ℕ, mass T ≠ 2 ^ n * mass x.1.2) : y.1.2 ≠ T := by
  intro eq
  rcases book_blank_on_the_ladder_or_held_by_one_way w x y go blank H with ⟨_, _, n, hn⟩ | ho
  · rw [eq] at hn; exact off n hn
  · rw [eq] at ho; exact mixed ho

theorem not_oneWay_of_two {F : JField} (A1 A2 B1 B2 : V3)
    (hA : F A1 A2 ≠ zeroJ) (hB : F B1 B2 ≠ zeroJ)
    (h1 : Odd ((A1.x + A1.y + A1.z) - (B1.x + B1.y + B1.z)))
    (h2 : Odd ((A2.x + A2.y + A2.z) - (B2.x + B2.y + B2.z))) : ¬ OneWay F := by
  rintro (⟨b, hb⟩ | ⟨b, hb⟩)
  · have ea := hb _ _ hA
    have eb := hb _ _ hB
    have : Even ((A1.x + A1.y + A1.z + b) - (B1.x + B1.y + B1.z + b)) := ea.sub eb
    rw [show (A1.x + A1.y + A1.z + b) - (B1.x + B1.y + B1.z + b) =
      (A1.x + A1.y + A1.z) - (B1.x + B1.y + B1.z) by ring] at this
    exact (Int.not_even_iff_odd.2 h1) this
  · have ea := hb _ _ hA
    have eb := hb _ _ hB
    have : Even ((A2.x + A2.y + A2.z + b) - (B2.x + B2.y + B2.z + b)) := ea.sub eb
    rw [show (A2.x + A2.y + A2.z + b) - (B2.x + B2.y + B2.z + b) =
      (A2.x + A2.y + A2.z) - (B2.x + B2.y + B2.z) by ring] at this
    exact (Int.not_even_iff_odd.2 h2) this

end APFOne.OneParity

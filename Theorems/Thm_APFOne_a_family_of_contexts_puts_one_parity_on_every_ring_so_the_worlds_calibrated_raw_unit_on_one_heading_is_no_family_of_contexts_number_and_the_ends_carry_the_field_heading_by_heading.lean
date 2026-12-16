/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 767; research, record 196)
name: APFOne_a_family_of_contexts_puts_one_parity_on_every_ring_so_the_worlds_calibrated_raw_unit_on_one_heading_is_no_family_of_contexts_number_and_the_ends_carry_the_field_heading_by_heading
title: A family of contexts puts one parity on every ring, so the world's calibrated raw unit on one heading is no
 family of contexts' number, and the ends carry the field heading by heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 21:26 Pacific: "proceed", on this seat's next step of 21:25 (MSG
 454): a family map that rebuilds the tied grid's joint field from its oriented multiplicity. Row 1548's note
 left open which object the ends are read on: families of contexts (FamilyN, rows 538 and 540) or families of
 rings on headings.
status: PROVED; research row under record 196.
statement: (1) In a family of contexts of any number of rings, every ring's number has real and imaginary parts of
 the parity of the family's length. (2) So a family of contexts of two rings puts at a place a number whose four
 parts are all of one parity. (3) The world's raw unit on the first heading, calibrated, is the number with parts
 1, 1, 0, 0. (4) It is the number of a family of held rings on headings (Sib's B.8). (5) It is the number of no
 family of contexts of two rings.
note: What it means. Through families of contexts, every ring of a family shares one parity, the family's length;
 so a single family of contexts cannot carry a field whose headings differ in parity, and the calibrated raw unit
 on one heading does (3, 5): it is odd on that heading and even on the other. That the world's own words reach a
 field with such a place is not shown here. Families of rings on
 headings carry it (4), as row 1548 and Sib's G-prime build them. So a family end that is to carry the field has to
 be read heading by heading, on families of contexts of one ring, which are families of rings on that heading. This
 answers, against families of contexts of two or more rings, the choice row 1548's note left open. WHAT IT DOES NOT
 SHOW. That a family map from source exists for the tied grid's joint field heading by heading; that the ends so
 read meet the Auditor's coverage of every eligible pair (MSG 454); a count change. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_rings_as_fields_a_held_ring_is_a_Gaussian_number_two_are_a_grid_place_a_family_is_the_field_there_by_its_oriented_multiplicity_holds_move_rings_and_the_turn_mixes_them
import Definitions.Def_APFSib_OnePlusIAPlacesNumberScaledRingByRingTheGridFieldCalibratedAndTheRawUnitOfEachWayOfAHeldRing
import Theorems.Thm_APFSib_G_prime_the_occupants_in_step_pair_holds_its_context_and_every_grid_fragment_keeps_every_place_the_number_of_a_family_of_held_rings_exactly_the_parity_of_each_heading

set_option autoImplicit false

open APFPaper6.TurnRule3 APFOccupant.AnyRings APFMark.Inside APFSib.MobiusOccupant.RingsAsFields
open APFSib.MobiusOccupant.Calibration

namespace APFOne.FamilyParity

variable {n : ℕ}

theorem signZ_odd (b : Bool) : signZ b % 2 = 1 := by cases b <;> decide

theorem tallyN_cons (c : CtxN n) (fam : FamilyN n) : tallyN (c :: fam) = waysN c + tallyN fam := by
  simp [tallyN]

/-- 1. **In a family of contexts, every ring's number has real and imaginary parts of the parity of the family's
length.** -/
theorem every_rings_number_has_the_parity_of_the_familys_length (fam : FamilyN n) (k : Fin n) :
    (numN (tallyN fam) k).re % 2 = (fam.length : ℤ) % 2 ∧
      (numN (tallyN fam) k).im % 2 = (fam.length : ℤ) % 2 := by
  induction fam with
  | nil => simp [tallyN, numN]
  | cons c fam ih =>
    rw [tallyN_cons, APFOccupant.AnyRings.numN_add]
    simp only [Pi.add_apply, Zsqrtd.re_add, Zsqrtd.im_add, numN_ways, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h3 := signZ_odd ((c k).2 3)
    have h7 := signZ_odd ((c k).2 7)
    omega

/-- 2. **So a family of contexts of two rings puts at a place a number whose four parts are all of one parity.** -/
theorem a_family_of_contexts_of_two_rings_puts_four_parts_of_one_parity (fam : FamilyN 2) :
    (placeNum (numN (tallyN fam))).r % 2 = (fam.length : ℤ) % 2 ∧
      (placeNum (numN (tallyN fam))).x % 2 = (fam.length : ℤ) % 2 ∧
      (placeNum (numN (tallyN fam))).y % 2 = (fam.length : ℤ) % 2 ∧
      (placeNum (numN (tallyN fam))).z % 2 = (fam.length : ℤ) % 2 := by
  have h0 := every_rings_number_has_the_parity_of_the_familys_length fam 0
  have h1 := every_rings_number_has_the_parity_of_the_familys_length fam 1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

/-- 3. **The world's raw unit on the first heading, calibrated, has parts 1, 1, 0, 0.** -/
theorem the_calibrated_raw_unit_on_the_first_heading :
    scaleNum onePlusI ⟨1, 0, 0, 0⟩ = ⟨1, 1, 0, 0⟩ := by decide

/-- 4. **It is the number of a family of held rings on headings** (Sib's B.8). -/
theorem it_is_the_number_of_a_family_of_held_rings_on_headings :
    ∃ fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St), (∀ m ∈ fam, APFPaper5.K1.SideAndRing.held m.2) ∧
      placeNum (numN (APFSib.MobiusOccupant.Bridge.ringsTally fam)) = ⟨1, 1, 0, 0⟩ :=
  (APFSib.MobiusOccupant.Bridge.a_place_holds_a_family_of_held_rings_exactly_when_each_headings_parts_are_of_one_parity
    _).mpr (by
      simp only [APFSib.MobiusOccupant.Bridge.PartsPaired]
      decide)

/-- 5. **It is the number of no family of contexts of two rings.** -/
theorem it_is_the_number_of_no_family_of_contexts_of_two_rings (fam : FamilyN 2) :
    placeNum (numN (tallyN fam)) ≠ ⟨1, 1, 0, 0⟩ := by
  intro h
  have hp := a_family_of_contexts_of_two_rings_puts_four_parts_of_one_parity fam
  rw [h] at hp
  simp only at hp
  omega

end APFOne.FamilyParity

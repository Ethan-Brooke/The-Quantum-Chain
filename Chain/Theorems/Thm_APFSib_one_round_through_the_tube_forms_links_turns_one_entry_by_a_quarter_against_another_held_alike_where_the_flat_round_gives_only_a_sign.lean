/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_one_round_through_the_tube_forms_links_turns_one_entry_by_a_quarter_against_another_held_alike_where_the_flat_round_gives_only_a_sign
title: One round through the tube form's links turns one entry by a quarter against another held alike, where the flat
 round gives only a sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 21:22 Pacific: "yes", to typing the exact pair found by this seat's script of
 21:20. Seeker 225 (Closet 4b1744e), noLocalQuarter: from the served state, no two runs keep a nonzero reference
 entry and turn another nonzero entry by i, by pass 215's conjugation law. The tube form is the world of record's
 links by the author's word of 27 November 13:31; the world of record as typed (APFOne) ticks with no links.
status: PROVED (standard axioms). Every value is computed by the kernel from the definitions on the master: Sib's tick
 through links, the tube form's links, the grid's own tick, and the place's complex parts.
statement: (1) Both inputs obey the flat receiver's law with constant one. (2) The values of both rounds at the
 reference and tested places. (3) After one round through the tube form's links, the two outputs agree at the
 reference place (first part i), and at the tested place the second's first part is i times the first's (one and
 i). (4) After the same round with no links, the outputs agree at the reference place and differ only by a sign at
 the tested place (one and minus one). (5) After the tube round, no one constant ties both tested first parts to
 their conjugates.
note: What it shows. Pass 215's law, which Seeker 225's noLocalQuarter rests on, does not survive the tube form's
 links: two inputs of the law come out of one linked round with a reference alike and a relative quarter turn, which
 the law forbids. So the obstruction to a readable relative quarter turn is the flat grid's, not the world's once
 its links are the tube form. What it does not show: that the inputs are fields the B06 service reaches in a world
 with links (they are inputs of the law, not served histories); that a paid test reads the difference; that the one
 world with the tube form's links (APFOne.Quarter, supplied) carries the served trial. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoInputsOfTheFlatReceiversLawOneRoundOfTheGridThroughTheTubeFormsLinksAndThroughNoLinksAndTheReferenceAndTestedPlaces

set_option autoImplicit false

open APFPaper6.TurnRule3
open scoped ComplexConjugate

namespace APFSib.TubeQuarter

/-! ## 1. The inputs obey the flat receiver's law -/

theorem the_first_input_obeys_the_flat_law : ObeysFlatLaw 1 inputA := by
  intro p
  by_cases h : p = ⟨-2, 0, -2⟩
  · subst h
    simp [inputA, flatTag, APFSib.Place.cpart, Complex.ext_iff]
  · simp [inputA, h, APFSib.Place.cpart, Complex.ext_iff]

theorem the_second_input_obeys_the_flat_law : ObeysFlatLaw 1 inputB := by
  intro p
  by_cases h1 : p = ⟨-2, -2, -2⟩
  · subst h1
    simp [inputB, flatTag, APFSib.Place.cpart, Complex.ext_iff, pow_two]
  by_cases h2 : p = ⟨-2, -2, 0⟩
  · subst h2
    simp [inputB, flatTag, APFSib.Place.cpart, Complex.ext_iff]
  by_cases h3 : p = ⟨-2, 0, 0⟩
  · subst h3
    simp [inputB, flatTag, APFSib.Place.cpart, Complex.ext_iff, pow_two]
  · simp [inputB, h1, h2, h3, APFSib.Place.cpart, Complex.ext_iff]

/-- **1.** Both inputs obey the flat receiver's law with constant one. -/
theorem both_inputs_obey_the_flat_law_with_constant_one : ObeysFlatLaw 1 inputA ∧ ObeysFlatLaw 1 inputB :=
  ⟨the_first_input_obeys_the_flat_law, the_second_input_obeys_the_flat_law⟩

/-! ## 2. The values of both rounds -/

theorem tube_first_at_reference : tubeRound inputA refPlace = ⟨0, 1, 0, 0⟩ := by
  apply Num4.ext <;> decide

theorem tube_first_at_tested : tubeRound inputA testPlace = ⟨1, 0, 0, 0⟩ := by
  apply Num4.ext <;> decide

theorem tube_second_at_reference : tubeRound inputB refPlace = ⟨0, 1, 0, 0⟩ := by
  apply Num4.ext <;> decide

theorem tube_second_at_tested : tubeRound inputB testPlace = ⟨0, 1, 0, 0⟩ := by
  apply Num4.ext <;> decide

theorem flat_first_at_reference : flatRound inputA refPlace = ⟨0, 1, 0, 0⟩ := by
  apply Num4.ext <;> decide

theorem flat_first_at_tested : flatRound inputA testPlace = ⟨1, 0, 0, 0⟩ := by
  apply Num4.ext <;> decide

theorem flat_second_at_reference : flatRound inputB refPlace = ⟨0, 1, 0, 0⟩ := by
  apply Num4.ext <;> decide

theorem flat_second_at_tested : flatRound inputB testPlace = ⟨-1, 0, 0, 0⟩ := by
  apply Num4.ext <;> decide

/-! ## 3. The tube round: a reference alike and a relative quarter turn -/

/-- **3.** After one round through the tube form's links, the two outputs agree at the reference place, with
first part i, and at the tested place the second's first part is i times the first's, which is one. -/
theorem the_tube_round_turns_the_tested_entry_by_a_quarter_with_the_reference_alike :
    APFSib.Place.cpart (tubeRound inputB refPlace) 0 = APFSib.Place.cpart (tubeRound inputA refPlace) 0 ∧
      APFSib.Place.cpart (tubeRound inputA refPlace) 0 = Complex.I ∧
      APFSib.Place.cpart (tubeRound inputB testPlace) 0 =
        Complex.I * APFSib.Place.cpart (tubeRound inputA testPlace) 0 ∧
      APFSib.Place.cpart (tubeRound inputA testPlace) 0 = 1 := by
  rw [tube_first_at_reference, tube_first_at_tested, tube_second_at_reference, tube_second_at_tested]
  simp [APFSib.Place.cpart, Complex.ext_iff]

/-! ## 4. The flat round: the same inputs, only a sign -/

/-- **4.** After the same round with no links, the outputs agree at the reference place and differ only by a
sign at the tested place. -/
theorem the_flat_round_gives_the_same_inputs_only_a_sign :
    APFSib.Place.cpart (flatRound inputB refPlace) 0 = APFSib.Place.cpart (flatRound inputA refPlace) 0 ∧
      APFSib.Place.cpart (flatRound inputA refPlace) 0 = Complex.I ∧
      APFSib.Place.cpart (flatRound inputB testPlace) 0 = -APFSib.Place.cpart (flatRound inputA testPlace) 0 ∧
      APFSib.Place.cpart (flatRound inputA testPlace) 0 = 1 := by
  rw [flat_first_at_reference, flat_first_at_tested, flat_second_at_reference, flat_second_at_tested]
  simp [APFSib.Place.cpart, Complex.ext_iff]

/-! ## 5. No pointwise law ties the two tested values -/

/-- **5.** After the tube round, no one constant ties both tested first parts to their conjugates: one and i
cannot obey one law of pass 215's kind at one place. -/
theorem no_one_constant_ties_both_tested_values_to_their_conjugates :
    ¬ ∃ κ : ℂ, conj (APFSib.Place.cpart (tubeRound inputA testPlace) 0) =
        κ * APFSib.Place.cpart (tubeRound inputA testPlace) 0 ∧
      conj (APFSib.Place.cpart (tubeRound inputB testPlace) 0) =
        κ * APFSib.Place.cpart (tubeRound inputB testPlace) 0 := by
  rintro ⟨κ, h1, h2⟩
  rw [tube_first_at_tested] at h1
  rw [tube_second_at_tested] at h2
  have e1 : κ = 1 := by
    have := h1
    simp [APFSib.Place.cpart, Complex.ext_iff] at this
    exact Complex.ext (by rw [Complex.one_re]; linarith [this.1]) (by rw [Complex.one_im]; linarith [this.2])
  subst e1
  simp [APFSib.Place.cpart, Complex.ext_iff] at h2
  norm_num at h2

end APFSib.TubeQuarter

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_clause_13_the_recombining_half_under_the_tube_form_at_every_class_a_word_brings_a_places_two_parts_together_through_arms_of_equal_size_so_their_relative_turn_shows_as_a_full_fringe
title: K3's clause 13, its recombining half, for one way under the tube form. At each of the four classes, the class's loop word run without its first making takes a number held at the place with both parts to the place alone, with the two parts brought together through two arms of equal size. So its record weight is five times the number's weight plus a term in the relative turn of the two parts, and for parts of equal size it runs over a full fringe: two numbers of weight ten that differ only by a half turn of one part leave nought and a hundred. The same holds at every place of the classes with odd first coordinate
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 15:35 Pacific: "Recombination sounds like gauge. We have a ton of holonomy
 work also if that's of use. Proceed." Paper 5 Supplement v7.33: complete operational path equivalence over every
 completion, "recombination context" and readout (lines 1455 to 1470); the global-phase kernel theorem, the
 common held orientation faithful in Held and killed by the record functor, and "Relative orientation remains
 represented whenever it changes a later recombination record. Only the diagonal common action is record-null"
 (lines 1813 to 1832). The codebank's irrational_gate_holonomy.py (Drive copy of 2026-10-13): its gate is
 -7 + 24i = (3 + 4i)^2 = (2 + i)^4, its Born fringe (1 + cos theta)/2, and its fail-closed premise
 "recombination_effect_witness_certified". This seat's files of 15:21 and 15:33. The builder's pass 249
 (every place reads as its class).
status: Theorems about the SUPPLIED world of record under the tube form, one way. No declared input is used.
 Nothing is derived from the inputs. Nothing here certifies a physical interface.
statement: in words.
 1. At the classes (1, 0) and (1, 1), nine ticks, the making with the axis at the loop's turning place, three ticks
    and the making with the axis at the place take a number held there with both parts to the place alone; as
    complex numbers the part left is (2 + i) times the part with the axis plus (-1 - 2i) times the other, or (2 - i)
    and (-1 + 2i). The two arms have the same size.
 2. At each of the four classes the record weight that word leaves is five times the number's weight plus a term
    in the products of its two parts: minus 8(ry + xz) minus or plus 6(xy - rz) at (1, 0) and (1, 1); minus or plus
    10(xy - rz) at (0, 0) and (0, 1), with three ticks first and nine after. As complex numbers, with A the part with
    the axis and B the other, the term is twice the real part of c A conj(B): c = -4 + 3i = i(3 + 4i) at (1, 0),
    -4 - 3i = -i(3 - 4i) at (1, 1), 5i at (0, 0) and -5i at (0, 1). Each c has size five.
 3. At (1, 0) and at (1, 1), two numbers of weight ten, each part of weight five, that differ only by a half turn
    of the part against the axis, leave nought and a hundred.
 4. At every place of the classes (1, 0) and (1, 1), the class's word moved there leaves the same record weight
    (by the builder's pass 249).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFSib_clause_13_by_math_under_the_tube_form_no_record_weight_after_any_completion_carries_the_turn_of_a_places_loop_word_only_its_size_so_for_one_way_its_circle_is_a_common_phase
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm

namespace APFSib.TubeLoops

theorem the_class_one_nought_recombining_word_brings_the_two_parts_together (v : Num4) :
    runThrough tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 0, 0⟩ true]) (onlyAt ⟨1, 0, 0⟩ v) =
      onlyAt ⟨1, 0, 0⟩ ⟨2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_1_0_0_at_0_m1_m1, three_from_0_m1_m1_at_1_0_0]
  congr 1
  simp only []
  ext <;> simp

theorem the_class_one_one_recombining_word_brings_the_two_parts_together (v : Num4) :
    runThrough tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, 2, 1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 1, 0⟩ true]) (onlyAt ⟨1, 1, 0⟩ v) =
      onlyAt ⟨1, 1, 0⟩ ⟨2 * v.r + v.x - v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_1_1_0_at_0_2_1, three_from_0_2_1_at_1_1_0]
  congr 1
  simp only []
  ext <;> simp

open Complex in
theorem as_complex_numbers_the_class_one_nought_word_is_two_arms_of_equal_size (v : Num4) :
    APFSib.Place.cpart (⟨2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z, 0, 0⟩ : Num4) 0 =
      (2 + I) * APFSib.Place.cpart v 0 + (-1 - 2 * I) * APFSib.Place.cpart v 1 := by
  apply Complex.ext <;> simp [APFSib.Place.cpart] <;> ring

open Complex in
theorem as_complex_numbers_the_class_one_one_word_is_two_arms_of_equal_size (v : Num4) :
    APFSib.Place.cpart (⟨2 * v.r + v.x - v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, 0, 0⟩ : Num4) 0 =
      (2 - I) * APFSib.Place.cpart v 0 + (-1 + 2 * I) * APFSib.Place.cpart v 1 := by
  apply Complex.ext <;> simp [APFSib.Place.cpart] <;> ring

theorem the_two_arms_have_equal_size :
    Complex.normSq (2 + Complex.I) = Complex.normSq (-1 - 2 * Complex.I) ∧
      Complex.normSq (2 - Complex.I) = Complex.normSq (-1 + 2 * Complex.I) := by
  constructor <;> simp [Complex.normSq_apply] <;> norm_num

theorem the_class_one_nought_record_weight_is_a_fringe (v : Num4) :
    recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 0, 0⟩ true]) true ⟨1, 0, 0⟩ v =
      5 * weight v - 8 * (v.r * v.y + v.x * v.z) - 6 * (v.x * v.y - v.r * v.z) := by
  unfold recordWeightAt
  rw [the_class_one_nought_recombining_word_brings_the_two_parts_together]
  simp [onlyAt, APFPaper6.MarkWorld.partOn, weight]
  ring

theorem the_class_one_one_record_weight_is_a_fringe (v : Num4) :
    recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, 2, 1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 1, 0⟩ true]) true ⟨1, 1, 0⟩ v =
      5 * weight v - 8 * (v.r * v.y + v.x * v.z) + 6 * (v.x * v.y - v.r * v.z) := by
  unfold recordWeightAt
  rw [the_class_one_one_recombining_word_brings_the_two_parts_together]
  simp [onlyAt, APFPaper6.MarkWorld.partOn, weight]
  ring


theorem the_class_nought_nought_record_weight_is_a_fringe (v : Num4) :
    recordWeightAt tubeFormLinks (APFSib.Holonomy.threeTicks ++ [.make ⟨1, -1, 1⟩ true] ++ APFSib.Holonomy.nineTicks ++
        [.make ⟨0, 0, 0⟩ true]) true ⟨0, 0, 0⟩ v = 5 * weight v - 10 * (v.x * v.y - v.r * v.z) := by
  unfold recordWeightAt
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [three_from_0_0_0_at_1_m1_1, nine_from_1_m1_1_at_0_0_0]
  simp [onlyAt, APFPaper6.MarkWorld.partOn, weight]
  ring

theorem the_class_nought_one_record_weight_is_a_fringe (v : Num4) :
    recordWeightAt tubeFormLinks (APFSib.Holonomy.threeTicks ++ [.make ⟨1, 2, 1⟩ true] ++ APFSib.Holonomy.nineTicks ++
        [.make ⟨0, 1, 0⟩ true]) true ⟨0, 1, 0⟩ v = 5 * weight v + 10 * (v.x * v.y - v.r * v.z) := by
  unfold recordWeightAt
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [three_from_0_1_0_at_1_2_1, nine_from_1_2_1_at_0_1_0]
  simp [onlyAt, APFPaper6.MarkWorld.partOn, weight]
  ring

open Complex in
/-- The fringe in complex numbers: five times the sizes of the two parts, plus twice the real part of a fixed number
times the part with the axis times the conjugate of the other. Only their relative turn enters. -/
theorem in_complex_numbers_the_class_one_nought_fringe_turns_on_i_times_three_plus_four_i (v : Num4) :
    recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 0, 0⟩ true]) true ⟨1, 0, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((-4 + 3 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re := by
  rw [the_class_one_nought_record_weight_is_a_fringe]
  simp [APFSib.Place.cpart, normSq_apply, weight]
  ring

open Complex in
/-- The fringe in complex numbers: five times the sizes of the two parts, plus twice the real part of a fixed number
times the part with the axis times the conjugate of the other. Only their relative turn enters. -/
theorem in_complex_numbers_the_class_one_one_fringe_turns_on_minus_i_times_three_minus_four_i (v : Num4) :
    recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, 2, 1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 1, 0⟩ true]) true ⟨1, 1, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((-4 - 3 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re := by
  rw [the_class_one_one_record_weight_is_a_fringe]
  simp [APFSib.Place.cpart, normSq_apply, weight]
  ring

open Complex in
/-- The fringe in complex numbers: five times the sizes of the two parts, plus twice the real part of a fixed number
times the part with the axis times the conjugate of the other. Only their relative turn enters. -/
theorem in_complex_numbers_the_class_nought_nought_fringe_turns_on_a_quarter_turn (v : Num4) :
    recordWeightAt tubeFormLinks (APFSib.Holonomy.threeTicks ++ [.make ⟨1, -1, 1⟩ true] ++ APFSib.Holonomy.nineTicks ++
        [.make ⟨0, 0, 0⟩ true]) true ⟨0, 0, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((5 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re := by
  rw [the_class_nought_nought_record_weight_is_a_fringe]
  simp [APFSib.Place.cpart, normSq_apply, weight]
  ring

open Complex in
/-- The fringe in complex numbers: five times the sizes of the two parts, plus twice the real part of a fixed number
times the part with the axis times the conjugate of the other. Only their relative turn enters. -/
theorem in_complex_numbers_the_class_nought_one_fringe_turns_on_the_other_quarter_turn (v : Num4) :
    recordWeightAt tubeFormLinks (APFSib.Holonomy.threeTicks ++ [.make ⟨1, 2, 1⟩ true] ++ APFSib.Holonomy.nineTicks ++
        [.make ⟨0, 1, 0⟩ true]) true ⟨0, 1, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((-5 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re := by
  rw [the_class_nought_one_record_weight_is_a_fringe]
  simp [APFSib.Place.cpart, normSq_apply, weight]
  ring

open Complex in
/-- The two odd classes' numbers are the three-four-five Gaussian integer and its conjugate, each turned a quarter
turn, so their size is five like the quarter turns' of the even classes. -/
theorem the_odd_classes_fringe_numbers_are_quarter_turns_of_three_plus_or_minus_four_i :
    (-4 + 3 * I : ℂ) = I * (3 + 4 * I) ∧ (-4 - 3 * I : ℂ) = -I * (3 - 4 * I) ∧
      normSq (-4 + 3 * I : ℂ) = 25 ∧ normSq (-4 - 3 * I : ℂ) = 25 ∧ normSq (5 * I : ℂ) = 25 := by
  refine ⟨by ring_nf; simp [I_sq]; ring, by ring_nf; simp [I_sq]; ring, ?_, ?_, ?_⟩ <;>
    simp [normSq_apply] <;> norm_num

/-- Full visibility at the class (1, 0): two held numbers with parts of weight five each, differing only by a half
turn of the part against the axis, leave nought and a hundred. -/
theorem at_the_class_one_nought_the_fringe_goes_from_nought_to_a_hundred :
    weight (⟨1, 2, 2, 1⟩ : Num4) = 10 ∧ weight (⟨1, 2, -2, -1⟩ : Num4) = 10 ∧
    recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 0, 0⟩ true]) true ⟨1, 0, 0⟩ ⟨1, 2, 2, 1⟩ = 0 ∧
    recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 0, 0⟩ true]) true ⟨1, 0, 0⟩ ⟨1, 2, -2, -1⟩ = 100 := by
  refine ⟨by simp [weight], by simp [weight], ?_, ?_⟩ <;>
    rw [the_class_one_nought_record_weight_is_a_fringe] <;> simp [weight]

/-- Full visibility at the class (1, 1). -/
theorem at_the_class_one_one_the_fringe_goes_from_nought_to_a_hundred :
    weight (⟨1, -2, 2, -1⟩ : Num4) = 10 ∧ weight (⟨1, -2, -2, 1⟩ : Num4) = 10 ∧
    recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, 2, 1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 1, 0⟩ true]) true ⟨1, 1, 0⟩ ⟨1, -2, 2, -1⟩ = 0 ∧
    recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, 2, 1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 1, 0⟩ true]) true ⟨1, 1, 0⟩ ⟨1, -2, -2, 1⟩ = 100 := by
  refine ⟨by simp [weight], by simp [weight], ?_, ?_⟩ <;>
    rw [the_class_one_one_record_weight_is_a_fringe] <;> simp [weight]

/-- At every place with odd first coordinate and even second, the class (1, 0) word moved there reads the same
fringe. -/
theorem at_every_place_of_the_class_one_nought_the_moved_word_reads_the_fringe (p : V3) (hx : p.x % 2 = 1)
    (hy : p.y % 2 = 0) (v : Num4) :
    recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++
        APFSib.Holonomy.threeTicks ++ [.make ⟨1, 0, 0⟩ true])) true p v =
      5 * weight v - 8 * (v.r * v.y + v.x * v.z) - 6 * (v.x * v.y - v.r * v.z) := by
  rw [every_place_reads_as_its_class_under_the_tube_form, show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy],
    the_class_one_nought_record_weight_is_a_fringe]

/-- At every place with both first coordinates odd, the class (1, 1) word moved there reads the same fringe. -/
theorem at_every_place_of_the_class_one_one_the_moved_word_reads_the_fringe (p : V3) (hx : p.x % 2 = 1)
    (hy : p.y % 2 = 1) (v : Num4) :
    recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.nineTicks ++ [.make ⟨0, 2, 1⟩ true] ++
        APFSib.Holonomy.threeTicks ++ [.make ⟨1, 1, 0⟩ true])) true p v =
      5 * weight v - 8 * (v.r * v.y + v.x * v.z) + 6 * (v.x * v.y - v.r * v.z) := by
  rw [every_place_reads_as_its_class_under_the_tube_form, show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy],
    the_class_one_one_record_weight_is_a_fringe]

end APFSib.TubeLoops

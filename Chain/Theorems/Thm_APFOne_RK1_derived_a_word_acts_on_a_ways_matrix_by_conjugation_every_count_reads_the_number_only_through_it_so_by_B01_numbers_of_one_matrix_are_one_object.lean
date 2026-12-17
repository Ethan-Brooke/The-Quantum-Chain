/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 731; research, record 196)
name: APFOne_RK1_derived_a_word_acts_on_a_ways_matrix_by_conjugation_every_count_reads_the_number_only_through_it_so_by_B01_numbers_of_one_matrix_are_one_object
title: RK1 derived: a word acts on a way's matrix by conjugation, every count reads the number only through it, so by
 B01 numbers of one matrix are one object
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 12:20 Pacific: "derive it", of RK1 (the TEE_UP of 12:15: read a way's
 number as the rank-one matrix it makes with its own adjoint, so a word acts by conjugation). Built on the two ways
 at a place (Def_APFPaper6_TwoWaysAtAPlace), the relay (Def_APFPaper6_MarkAndMaking) and the definitions of this
 pass. Rulings used: B01; 19 November (N 120), where ways meet what is counted is the ways one at a time and two at a
 time, and nothing further; call 12 (b), nought across headings (records 110 and 111).
status: PROVED (standard axioms). Statement 7 rests on its premise hcounts, named in the note.
statement: in words. A way's number is its two complex parts; its matrix is the matrix they make with their own
 adjoint. An operation on a way acts on its parts by its matrix.
 1. An operation on a way acts on its two parts by its matrix.
 2. An operation on a way acts on the matrix by conjugation.
 3. A number and its knock make one matrix.
 4. The matrix's entries are the counts one at a time on each heading, and the corner: the part on the heading with
    the axis times the conjugate of the part against it.
 5. Two numbers make one matrix exactly when those counts agree.
 6. A count on one heading after any operation on the way reads the number only through its matrix.
 7. With B01, and every record a count on one heading after some operation on the way, two numbers that make one
    matrix are one object.
 8. One tick's coin reads the corner's second count: the weight on the heading with the axis after the relay is the
    two weights now with twice it added; on the heading against, taken away.
 9. The matrix forgets more than the knock: (1 + 2i, 0) and (2 + i, 0) make one matrix, and neither is the other
    times a power of the knock. It forgets a common turn of size one, as a ray forgets its phase.
 10. The matrix of ways that meet is taken whole: a way and its knock make one matrix, yet met with a third way they
    weigh differently.
note: What is derived. RK1's two halves, as far as records go: a word acts on the matrix by conjugation (2), and the
 matrix carries everything a count reads (6), so by B01 numbers of one matrix are one object (7). The premise of 7:
 every record of a way at a place is a count on one heading after some operation on the way. It is N 120 ("one at
 a time ... and nothing further") with call 12 (b) (nought across headings), said of one way; that the world's words
 on one way are operations on it is row 1580's statement 5 (a map that goes with sums and the knock). Not derived:
 that numbers of different matrices are different objects. One tick reads the corner's second count (8); its first
 count would be read where paths of the walk meet again, and that is not typed here. So the object is shown to be no
 finer than the matrix, not yet exactly the matrix. Taken whole for a field (10). Nothing here says a weight, a
 trace or a count is a probability. Research row: not an installed count change (record 196). No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWaysNumberAsTwoComplexPartsTheMatrixItMakesWithItsOwnAdjointAndTheMatrixOfAnOperationOnAWay
import Definitions.Def_APFPaper6_MarkAndMaking
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix

namespace APFOne.RankOne

/-- 1. An operation on a way acts on its two parts by its matrix. -/
theorem an_operation_on_a_way_acts_on_its_parts_by_its_matrix (A B q : Num4) :
    amp (opOn A B q) = wordMatrix A B *ᵥ amp q := by
  funext i
  fin_cases i <;>
    simp [amp, opOn, nadd, cmul, wordMatrix, mulVec, dotProduct, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

/-- 2. **An operation on a way acts on the matrix by conjugation.** -/
theorem an_operation_on_a_way_acts_on_the_matrix_by_conjugation (A B q : Num4) :
    ray (opOn A B q) = wordMatrix A B * ray q * (wordMatrix A B)ᴴ := by
  rw [ray, an_operation_on_a_way_acts_on_its_parts_by_its_matrix, ray]
  ext i j
  simp only [vecMulVec_apply, mul_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
    Fin.sum_univ_two, star_add, star_mul']
  ring

/-- 3. The knock drops out: a number and its knock make one matrix. -/
theorem a_number_and_its_knock_make_one_matrix (q : Num4) : ray (quarter q) = ray q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ray, amp, quarter, vecMulVec_apply] <;> apply Complex.ext <;> simp <;> ring

/-- 4. The matrix's entries are the number's counts one at a time and two at a time: the weight on each heading,
and the product of the part on the heading with the axis and the conjugate of the part against it. -/
theorem the_matrixs_entries_are_the_counts_one_and_two_at_a_time (q : Num4) :
    ray q 0 0 = ⟨((q.r ^ 2 + q.x ^ 2 : ℤ) : ℝ), 0⟩ ∧ ray q 1 1 = ⟨((q.y ^ 2 + q.z ^ 2 : ℤ) : ℝ), 0⟩ ∧
      ray q 0 1 = ⟨((q.r * q.y + q.x * q.z : ℤ) : ℝ), ((q.x * q.y - q.r * q.z : ℤ) : ℝ)⟩ ∧
      ray q 1 0 = star (ray q 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ray, amp, vecMulVec_apply] <;> apply Complex.ext <;> simp <;> ring

/-- 5. Two numbers make one matrix exactly when their counts one and two at a time agree. -/
theorem two_numbers_make_one_matrix_exactly_when_their_counts_one_and_two_at_a_time_agree (q q' : Num4) :
    ray q = ray q' ↔ (q.r ^ 2 + q.x ^ 2 = q'.r ^ 2 + q'.x ^ 2 ∧ q.y ^ 2 + q.z ^ 2 = q'.y ^ 2 + q'.z ^ 2 ∧
      q.r * q.y + q.x * q.z = q'.r * q'.y + q'.x * q'.z ∧ q.x * q.y - q.r * q.z = q'.x * q'.y - q'.r * q'.z) := by
  obtain ⟨h00, h11, h01, h10⟩ := the_matrixs_entries_are_the_counts_one_and_two_at_a_time q
  obtain ⟨h00', h11', h01', h10'⟩ := the_matrixs_entries_are_the_counts_one_and_two_at_a_time q'
  constructor
  · intro h
    have e00 := congrFun (congrFun h 0) 0
    have e11 := congrFun (congrFun h 1) 1
    have e01 := congrFun (congrFun h 0) 1
    rw [h00, h00'] at e00
    rw [h11, h11'] at e11
    rw [h01, h01'] at e01
    have e00r := congrArg Complex.re e00
    have e11r := congrArg Complex.re e11
    have e01r := congrArg Complex.re e01
    have e01i := congrArg Complex.im e01
    simp only at e00r e11r e01r e01i
    exact ⟨by exact_mod_cast e00r, by exact_mod_cast e11r, by exact_mod_cast e01r, by exact_mod_cast e01i⟩
  · rintro ⟨a, b, c, d⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; rw [h00, h00', a]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [h01, h01', c, d]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [h10, h10', h01, h01', c, d]
    · simp only [Fin.isValue, Fin.mk_one]; rw [h11, h11', b]

/-- 6. A count of one heading after any operation on the way reads the number only through its matrix: two numbers
that make one matrix give one count on each heading after every operation. -/
theorem a_count_on_a_heading_after_any_operation_reads_the_number_only_through_its_matrix (A B q q' : Num4)
    (h : ray q = ray q') :
    (opOn A B q).r ^ 2 + (opOn A B q).x ^ 2 = (opOn A B q').r ^ 2 + (opOn A B q').x ^ 2 ∧
      (opOn A B q).y ^ 2 + (opOn A B q).z ^ 2 = (opOn A B q').y ^ 2 + (opOn A B q').z ^ 2 := by
  have hc : ray (opOn A B q) = ray (opOn A B q') := by
    rw [an_operation_on_a_way_acts_on_the_matrix_by_conjugation,
      an_operation_on_a_way_acts_on_the_matrix_by_conjugation, h]
  obtain ⟨a, b, -, -⟩ :=
    (two_numbers_make_one_matrix_exactly_when_their_counts_one_and_two_at_a_time_agree _ _).1 hc
  exact ⟨a, b⟩

/-- 7. **The way's object at a place is no finer than its matrix.** Say B01 of a way at a place, and say of its
records what was ruled: what is counted is the ways one at a time (19 November, N 120, "and nothing further"), and
nought across headings (call 12 (b), record 111), so that every record is a count on one heading after some
operation on the way. Then two numbers that make one matrix are one object. -/
theorem two_numbers_that_make_one_matrix_are_one_object {O Rk V : Type*} (obj : Num4 → O) (rec : Rk → O → V)
    (hB01 : ∀ o o' : O, (∀ k, rec k o = rec k o') → o = o')
    (hcounts : ∀ k, ∃ (A B : Num4) (s : Bool) (g : ℤ → V), ∀ q, rec k (obj q) =
      g (if s then (opOn A B q).r ^ 2 + (opOn A B q).x ^ 2 else (opOn A B q).y ^ 2 + (opOn A B q).z ^ 2))
    (q q' : Num4) (h : ray q = ray q') : obj q = obj q' := by
  apply hB01
  intro k
  obtain ⟨A, B, s, g, hg⟩ := hcounts k
  obtain ⟨h1, h2⟩ := a_count_on_a_heading_after_any_operation_reads_the_number_only_through_its_matrix A B q q' h
  rw [hg, hg]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [h2]
  · simp only [↓reduceIte]; rw [h1]

/-- 8. One tick's coin reads a count across the two parts: the weight on the heading with the axis after the relay
is the two weights now, with twice the second count of the matrix's corner added; on the heading against, taken
away. -/
theorem the_relays_counts_read_the_matrixs_corner (q : Num4) :
    (APFPaper6.MarkWorld.relay q).r ^ 2 + (APFPaper6.MarkWorld.relay q).x ^ 2 =
        (q.r ^ 2 + q.x ^ 2) + (q.y ^ 2 + q.z ^ 2) + 2 * (q.x * q.y - q.r * q.z) ∧
      (APFPaper6.MarkWorld.relay q).y ^ 2 + (APFPaper6.MarkWorld.relay q).z ^ 2 =
        (q.r ^ 2 + q.x ^ 2) + (q.y ^ 2 + q.z ^ 2) - 2 * (q.x * q.y - q.r * q.z) := by
  constructor <;> simp [APFPaper6.MarkWorld.relay] <;> ring

/-- 9. The matrix forgets more than the knock: (1 + 2i, 0) and (2 + i, 0) make one matrix, and neither is the other
times a power of the knock. A common turn of size one is forgotten, as a ray forgets its phase. -/
theorem the_matrix_forgets_a_common_turn_of_size_one_not_only_the_knock :
    ray ⟨1, 2, 0, 0⟩ = ray ⟨2, 1, 0, 0⟩ ∧
      (⟨2, 1, 0, 0⟩ : Num4) ≠ ⟨1, 2, 0, 0⟩ ∧ (⟨2, 1, 0, 0⟩ : Num4) ≠ quarter ⟨1, 2, 0, 0⟩ ∧
      (⟨2, 1, 0, 0⟩ : Num4) ≠ quarter (quarter ⟨1, 2, 0, 0⟩) ∧
      (⟨2, 1, 0, 0⟩ : Num4) ≠ quarter (quarter (quarter ⟨1, 2, 0, 0⟩)) := by
  refine ⟨(two_numbers_make_one_matrix_exactly_when_their_counts_one_and_two_at_a_time_agree _ _).2
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [quarter]

/-- 10. **The matrix of a field is taken whole.** Two ways' matrices, taken one way at a time, do not fix what is
counted where they meet: a way and its knock make one matrix, yet met with a third way they weigh differently. -/
theorem the_matrix_of_ways_that_meet_is_taken_whole :
    ray ⟨1, 0, 0, 0⟩ = ray (quarter ⟨1, 0, 0, 0⟩) ∧
      weight (nadd ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ≠ weight (nadd ⟨1, 0, 0, 0⟩ (quarter ⟨1, 0, 0, 0⟩)) := by
  refine ⟨(a_number_and_its_knock_make_one_matrix _).symm, ?_⟩
  simp [weight, nadd, quarter]

end APFOne.RankOne

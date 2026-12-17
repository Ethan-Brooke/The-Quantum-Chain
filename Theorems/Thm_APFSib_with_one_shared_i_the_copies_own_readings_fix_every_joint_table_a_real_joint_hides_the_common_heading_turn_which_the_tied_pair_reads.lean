/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_with_one_shared_i_the_copies_own_readings_fix_every_joint_table_a_real_joint_hides_the_common_heading_turn_which_the_tied_pair_reads
title: Local readout at the K4 end. With one shared i, the copies' own readings fix every joint table (16 against 16),
 the conjugate part's too; with no i, one joint table is hidden from every pair of real readings (10 against 9), and it
 is the common heading turn, which the tied pair reads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 11:24: "yews" (yes), to this seat's offer of 11:21: test whether B06's "drawn
 alone" and record 200 give local readout at the K4 end, typed against the counts 16 against 16 and 10 against 9 (the
 builder's tee-up of 20 November, section 3, quoting the codebank).
status: theorems on Mathlib alone; no definition. A copy is a number over its two modes (index 0 and 1). A copy's own
 readings are its K2 readings, read as Hermitian tables M over its two modes (row 569's reading, one complex number per
 mode). A joint table D over two copies is read by a pair of the copies' own readings M, N as the sum of
 D i k j l * M i j * N k l. The common heading turn is J, (v0, v1) to (-v1, v0), the installed ring operation on two
 ordered outputs read as signs (Seeker 241). The tied pair is the antisymmetric table, TwoWays.singlet read with 0 for
 the heading with and 1 for the heading against. Research under record 196; no count change.
statement: in words.
 1. A 2-by-2 table that every Hermitian table reads as nought is nought.
 2. With one shared i: a joint table that every pair of the copies' own readings reads as nought is nought. The
    copies' own readings fix every joint table (16 against 16).
 3. The same holds with the second copy read the other way round: the conjugate part is fixed by the copies' own
    readings as well. So local readout alone cannot choose between the product part and the conjugate part.
 4. With no i (real tables): the joint table J (x) J is not nought, is symmetric as a joint table, and every pair of
    real symmetric readings reads it as nought (10 against 9).
 5. With a shared i the same table is minus the product of one Hermitian reading of each copy: J (x) J = -(Y (x) Y),
    with Y = i J. So the copies' own readings read it.
 6. On the tied pair, turning the first copy's headings by J is minus turning the second copy's by J, and turning both
    leaves the tied pair as it was.
 7. The tied pair reads the table J (x) J as 2, not nought.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. That a composite of copies is read only
 through the copies' own readings is the reading under test, not an input; these theorems say what it would give.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.LocalReadout

open Complex

/-- 1. A 2-by-2 table that every Hermitian table reads as nought is nought. -/
theorem a_two_by_two_table_every_hermitian_reading_reads_as_nought_is_nought
    (C : Fin 2 → Fin 2 → ℂ)
    (h : ∀ M : Fin 2 → Fin 2 → ℂ, (∀ i j, M j i = star (M i j)) →
      ∑ i, ∑ j, C i j * M i j = 0) :
    C = 0 := by
  have h00 := h (fun i j => if i = 0 ∧ j = 0 then 1 else 0)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  have h11 := h (fun i j => if i = 1 ∧ j = 1 then 1 else 0)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  have hX := h (fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  have hY := h (fun i j => if i = 0 ∧ j = 1 then -I else if i = 1 ∧ j = 0 then I else 0)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [Complex.star_def])
  simp [Fin.sum_univ_two] at h00 h11 hX hY
  have h01 : C 0 1 = 0 := by
    linear_combination (1 / 2 : ℂ) * hX + (I / 2) * hY + ((C 0 1 - C 1 0) / 2) * I_sq
  have h10 : C 1 0 = 0 := by linear_combination hX - h01
  funext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]

/-- 2. With one shared i, the copies' own readings fix every joint table: a joint table that every pair of the
copies' own readings reads as nought is nought (16 against 16). -/
theorem with_one_shared_i_a_joint_table_every_pair_of_the_copies_own_readings_reads_as_nought_is_nought
    (D : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (h : ∀ M N : Fin 2 → Fin 2 → ℂ, (∀ i j, M j i = star (M i j)) →
      (∀ i j, N j i = star (N i j)) →
      ∑ i, ∑ j, ∑ k, ∑ l, D i k j l * M i j * N k l = 0) :
    D = 0 := by
  have hN : ∀ N : Fin 2 → Fin 2 → ℂ, (∀ i j, N j i = star (N i j)) →
      (fun i j => ∑ k, ∑ l, D i k j l * N k l) = 0 := by
    intro N hNh
    apply a_two_by_two_table_every_hermitian_reading_reads_as_nought_is_nought
    intro M hM
    rw [← h M N hM hNh]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  funext i k j l
  have hD := a_two_by_two_table_every_hermitian_reading_reads_as_nought_is_nought
    (fun k l => D i k j l) (fun N hNh => by
      have h2 := congrFun (congrFun (hN N hNh) i) j
      simpa using h2)
  simpa using congrFun (congrFun hD k) l

/-- 3. The conjugate part too: with the second copy read the other way round, a joint table that every pair of the
copies' own readings reads as nought is nought. Local readout alone does not choose between the two parts. -/
theorem the_conjugate_part_is_fixed_by_the_copies_own_readings_as_well
    (D : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (h : ∀ M N : Fin 2 → Fin 2 → ℂ, (∀ i j, M j i = star (M i j)) →
      (∀ i j, N j i = star (N i j)) →
      ∑ i, ∑ j, ∑ k, ∑ l, D i k j l * M i j * star (N k l) = 0) :
    D = 0 := by
  apply with_one_shared_i_a_joint_table_every_pair_of_the_copies_own_readings_reads_as_nought_is_nought
  intro M N hM hN
  have h3 := h M (fun k l => N l k) hM (fun i j => hN j i)
  have e : ∀ k l, star (N l k) = N k l := fun k l => (hN l k).symm
  simpa only [e] using h3

/-- 4. With no i: the common heading turn J (x) J is a symmetric joint table, not nought, that every pair of real
symmetric readings reads as nought (10 against 9). -/
theorem with_no_i_the_common_heading_turn_is_a_joint_table_no_pair_of_real_readings_reads
    (J : Fin 2 → Fin 2 → ℝ) (hJ : J = ![![0, -1], ![1, 0]]) :
    (fun i k j l => J i j * J k l) ≠ (0 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) ∧
    (∀ i k j l, J i j * J k l = J j i * J l k) ∧
    ∀ M N : Fin 2 → Fin 2 → ℝ, (∀ i j, M j i = M i j) → (∀ i j, N j i = N i j) →
      ∑ i, ∑ j, ∑ k, ∑ l, J i j * J k l * M i j * N k l = 0 := by
  subst hJ
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · have h1 := congrFun (congrFun (congrFun (congrFun h0 0) 0) 1) 1
    norm_num at h1
  · intro i k j l
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp
  · intro M N hM hN
    have a := hM 0 1
    have b := hN 0 1
    simp only [Fin.sum_univ_two]
    simp
    rw [a, b]
    ring

/-- 5. With a shared i the same table is minus the product of one Hermitian reading of each copy, Y = i J. -/
theorem with_a_shared_i_the_common_heading_turn_is_minus_a_product_of_the_copies_own_readings
    (J : Fin 2 → Fin 2 → ℝ) (hJ : J = ![![0, -1], ![1, 0]])
    (Y : Fin 2 → Fin 2 → ℂ) (hY : Y = fun i j => I * (J i j : ℂ)) :
    (∀ i j, Y j i = star (Y i j)) ∧
    ∀ i k j l, ((J i j * J k l : ℝ) : ℂ) = -(Y i j * Y k l) := by
  subst hJ hY
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Complex.star_def]
  · intro i k j l
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp

/-- 6. On the tied pair, turning the first copy's headings by J is minus turning the second copy's by J, and
turning both leaves the tied pair as it was. -/
theorem on_the_tied_pair_a_turn_of_the_first_is_minus_a_turn_of_the_second_and_a_turn_of_both_leaves_it
    (J E : Fin 2 → Fin 2 → ℤ) (hJ : J = ![![0, -1], ![1, 0]]) (hE : E = ![![0, 1], ![-1, 0]]) :
    (∀ a b, ∑ c, J a c * E c b = -(∑ c, J b c * E a c)) ∧
    (∀ a b, ∑ c, ∑ d, J a c * J b d * E c d = E a b) := by
  subst hJ hE
  refine ⟨?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

/-- 7. The tied pair reads the common heading turn as 2, not nought. -/
theorem the_tied_pair_reads_the_common_heading_turn_as_two
    (J E : Fin 2 → Fin 2 → ℤ) (hJ : J = ![![0, -1], ![1, 0]]) (hE : E = ![![0, 1], ![-1, 0]]) :
    ∑ a, ∑ b, ∑ c, ∑ d, E a b * (J a c * J b d) * E c d = 2 := by
  subst hJ hE
  simp [Fin.sum_univ_two]

end APFSib.LocalReadout

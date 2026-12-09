/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_the_loop_word_tied_in_four_loops_and_seven_are_twenty_four_quarter_turns_its_sign_follows_the_link_a_second_loop_word_undoes_it_and_clauses_16_17_19_and_20_hold_on_the_worlds_word
title: The loop word of 13:10 tied in to the framework. On the plane of the part with the axis at the origin, four loop words and seven times the word that does nothing are twenty-four quarter turns, so the quarter turn is in the real algebra the loop word generates, in Paper 5's form J = (25R + 7)/24; with the link of count three it is the quarter turn the other way. A undoing loop word acts by -4 + 2i, and two loops then two undoing loops give a hundred times the part. Every integer count of the three-four-five turn is a run's action up to a positive size, so clauses 16 and 17 hold on the world's word, and clauses 19 and 20 follow
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 13:27 Pacific: "yes", to this seat's proposal of 13:16 (the quarter
 turn from the loop word, clauses 16 and 17 on the world's word, clauses 13 and 14). This seat's clause 18 file of
 13:10 and its K3 file of 11:20 (the three-four-five turn's counts: on the circle, near every turn, distinct, near
 the identity to first order). The builder's pass 246 (the world of record at one link; six ticks at the origin by
 fluxNum). Paper 5 Supplement v7.33: J = (25R + 7I)/24 "an identity of exact rational arithmetic" (line 3508), effective relative-loop holonomy with reversal-as-inverse (Q4).
status: Theorems about the SUPPLIED one world of record at one link, one way, at the origin, and ordinary
 mathematics about two-by-two real matrices. No declared input is used. Nothing is derived from the inputs.
statement: in words.
 1. The matrix of a complex number on the plane takes products to products, one to one, sums to sums, a real
    number to that multiple of one, and acts on a point as the number multiplies it.
 2. The loop word n times over acts on the plane of the part with the axis by the n-th power of the matrix of
    2 + i; the quarter turn acts there by the matrix of i.
 3. (2 + i) to the fourth is -7 + 24i. So four loops plus seven times one are twenty-four times the quarter
    turn, and the quarter turn is in the real algebra the loop word's matrix generates.
 4. In Paper 5's form: R, a twenty-fifth of four loops, has trace -14/25 and determinant one, 25R + 7 is 24J,
    and J times J is minus one.
 5. With the link of count three, six ticks at (-2, 0, -2) and nine ticks at (-1, -1, -1) are written out, the
    loop word multiplies the part with the axis by 2 - i, and four such loops plus seven are twenty-four times the
    quarter turn the other way.
 6. With the link, six ticks at (0, -2, 0), (0, -2, 2) and (0, 0, 2), and nine ticks to the part against the axis
    at (-1, -1, 1), are written out; three ticks bring a part against the axis from there to the origin, turned
    over, at any link count.
 7. So the undoing loop word multiplies the part with the axis by -4 + 2i, n times over n times; (-4 + 2i) squared
    is twenty times the inverse of the three-four-five turn; and two loops then two undoing loops give a hundred
    times the part, everything else nought.
 8. Every integer count of the three-four-five turn is the action of a run of the world on the part with the axis
    at the origin, times a positive size: loops for counts not below nought, undoing loops for the rest. On the
    plane, a run's action is that size times the matrix of its turn.
 9. Clause 16 on the world's word: for every fineness there is a run acting by a positive multiple of the turn
    exp(t i), with t between nought and the fineness, and exp(t i) is one plus t times the quarter turn up to t
    squared.
 10. Clause 17 on the world's word, in matrix form: for every rotation of the plane and every fineness there is a
     run acting by a positive multiple of the matrix of a turn on the circle, each of whose entries is nearer the
     rotation's than the fineness.
 11. Clauses 19 and 20 on the world's word: the matrix of every turn commutes with the quarter turn and with every
     rotation.
 12. The theorem of record joins 3, the quarter turn on the plane, 5, 7, 8 and 11.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_TheRealMatrixOfAComplexNumberOnThePlaneOfAPartAndASecondLoopWordOfOneWayThatUndoesTheFirst
import Theorems.Thm_APFSib_K3_clause_18_derived_in_the_one_world_of_record_at_one_link_a_loop_word_of_one_way_turns_the_part_with_the_axis_by_two_plus_i_so_its_repeats_carry_the_three_four_five_turn_to_any_fineness

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror Complex Matrix

namespace APFSib.Holonomy

theorem cmat_mul (a b : ℂ) : cmat (a * b) = cmat a * cmat b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem cmat_one : cmat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cmat]

theorem cmat_pow (a : ℂ) (n : ℕ) : cmat (a ^ n) = cmat a ^ n := by
  induction n with
  | zero => simp [cmat_one]
  | succ n ih => rw [pow_succ, cmat_mul, ih, pow_succ]

theorem cmat_add (a b : ℂ) : cmat (a + b) = cmat a + cmat b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cmat]; ring

theorem cmat_ofReal (t : ℝ) : cmat (t : ℂ) = t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cmat]

theorem cmat_smul (t : ℝ) (a : ℂ) : cmat ((t : ℂ) * a) = t • cmat a := by
  rw [cmat_mul, cmat_ofReal, smul_mul_assoc, one_mul]

theorem cmat_mulVec (w a : ℂ) : cmat w *ᵥ ![a.re, a.im] = ![(w * a).re, (w * a).im] := by
  ext i; fin_cases i <;> simp [cmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem planeOf_eq (q : Num4) : planeOf q = ![(APFSib.Place.cpart q 0).re, (APFSib.Place.cpart q 0).im] := by
  ext i; fin_cases i <;> simp [planeOf, APFSib.Place.cpart]

theorem the_loop_word_n_times_over_acts_on_the_plane_of_the_part_with_the_axis_by_the_nth_power_of_its_matrix
    (n : ℕ) (q : Num4) : planeOf (twoPlusI^[n] q) = cmat (2 + I) ^ n *ᵥ planeOf q := by
  rw [planeOf_eq, planeOf_eq, the_first_part_after_n_times_is_two_plus_i_to_the_n_times_the_first_part,
    ← cmat_pow, cmat_mulVec]

theorem the_quarter_turn_acts_on_the_plane_of_the_part_with_the_axis_by_the_matrix_of_i (q : Num4) :
    planeOf (iTurn q) = cmat I *ᵥ planeOf q := by
  rw [iTurn_apply, planeOf_eq, planeOf_eq, cmat_mulVec]
  ext i; fin_cases i <;> simp [APFSib.Place.cpart]

theorem two_plus_i_to_the_fourth : (2 + I) ^ 4 = -7 + 24 * I := by
  have h : (2 + I) ^ 4 = ((2 + I) ^ 2) ^ 2 := by ring
  rw [h, two_plus_i_squared_is_five_times_the_three_four_five_turn, APFSib.ThreeFourFive.z]
  ring_nf; rw [Complex.I_sq]; ring

theorem four_loops_and_seven_are_twenty_four_quarter_turns :
    cmat (2 + I) ^ 4 + (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (24 : ℝ) • cmat I := by
  rw [← cmat_pow, two_plus_i_to_the_fourth, ← cmat_ofReal, ← cmat_add, ← cmat_smul]
  congr 1; push_cast; ring

theorem the_quarter_turn_is_in_the_real_algebra_the_loop_word_generates :
    cmat I ∈ Algebra.adjoin ℝ {cmat (2 + I)} := by
  have h : cmat I = (1 / 24 : ℝ) • (cmat (2 + I) ^ 4 + (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [four_loops_and_seven_are_twenty_four_quarter_turns, smul_smul]; norm_num
  rw [h]
  have hA : cmat (2 + I) ∈ Algebra.adjoin ℝ {cmat (2 + I)} := Algebra.subset_adjoin rfl
  refine Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.pow_mem _ hA 4) ?_) _
  exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _

theorem in_paper_5s_form_r_has_trace_minus_fourteen_over_twenty_five_and_twenty_five_r_and_seven_are_twenty_four_j :
    let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 25 : ℝ) • cmat (2 + I) ^ 4
    R 0 0 + R 1 1 = -14 / 25 ∧ R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 ∧ (25 : ℝ) • R + (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (24 : ℝ) • cmat I ∧
      cmat I * cmat I = -1 := by
  intro R
  have hR : R = cmat ((-7 / 25 : ℝ) + (24 / 25 : ℝ) * I) := by
    show (1 / 25 : ℝ) • cmat (2 + I) ^ 4 = _
    rw [← cmat_pow, two_plus_i_to_the_fourth, ← cmat_smul]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR]; simp [cmat]; norm_num
  · rw [hR]; simp [cmat]; norm_num
  · rw [smul_smul]; norm_num; exact four_loops_and_seven_are_twenty_four_quarter_turns
  · rw [← cmat_mul, Complex.I_mul_I, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, cmat_ofReal]; simp


theorem iPow_three_eq (q : Num4) : iPow 3 q = ⟨q.x, -q.r, q.z, -q.y⟩ := by
  show iTurn (iTurn (iTurn q)) = _
  simp only [iTurn_apply]; ext <;> simp

theorem six_ticks_at_minus_two_nought_minus_two_with_the_link_of_count_three (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks 3) (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, -2⟩ =
      ⟨0, 0, -v.r + v.x + v.y - v.z, -v.r - v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, iPow_three_eq, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem with_the_link_of_count_three_nine_ticks_leave_two_minus_i_times_the_part_with_the_axis_at_the_loop_place
    (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough (APFOne.Quarter.witnessLinks 3) nineTicks
      (onlyAt ⟨0, 0, 0⟩ v) loopPlace) =
    ⟨2 * v.r + v.x + v.y + 2 * v.z, -v.r + 2 * v.x - 2 * v.y + v.z, 0, 0⟩ := by
  rw [nine_ticks_are_six_then_three]
  simp only [loopPlace, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, V3.mk.injEq]
  norm_num
  rw [six_ticks_at_minus_two_minus_two_minus_two, six_ticks_at_minus_two_minus_two_nought,
    six_ticks_at_minus_two_nought_nought, six_ticks_at_minus_two_nought_minus_two_with_the_link_of_count_three]
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem with_the_link_of_count_three_the_loop_word_multiplies_the_part_with_the_axis_by_two_minus_i
    (ψ : V3 → Num4) :
    runThrough (APFOne.Quarter.witnessLinks 3) loopWord ψ =
      onlyAt ⟨0, 0, 0⟩ ⟨2 * (ψ ⟨0, 0, 0⟩).r + (ψ ⟨0, 0, 0⟩).x, -(ψ ⟨0, 0, 0⟩).r + 2 * (ψ ⟨0, 0, 0⟩).x, 0, 0⟩ := by
  simp only [loopWord, runThrough_append, runThrough_one_making]
  set v := APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩) with hv
  have h9 := with_the_link_of_count_three_nine_ticks_leave_two_minus_i_times_the_part_with_the_axis_at_the_loop_place v
  have hy : v.y = 0 := by simp [hv, APFPaper6.MarkWorld.partOn]
  have hz : v.z = 0 := by simp [hv, APFPaper6.MarkWorld.partOn]
  rw [h9, hy, hz, three_ticks_bring_the_part_with_the_axis_from_the_loop_place_to_the_origin]
  congr 1
  simp [hv, APFPaper6.MarkWorld.partOn]

theorem two_minus_i_to_the_fourth : (2 - Complex.I) ^ 4 = -7 - 24 * Complex.I := by
  ring_nf
  rw [show Complex.I ^ 4 = 1 from Complex.I_pow_four, show Complex.I ^ 3 = -Complex.I by
    rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
  ring

theorem with_the_link_of_count_three_four_loops_and_seven_are_twenty_four_quarter_turns_the_other_way :
    cmat (2 - Complex.I) ^ 4 + (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (24 : ℝ) • cmat (-Complex.I) := by
  rw [← cmat_pow, two_minus_i_to_the_fourth, ← cmat_ofReal, ← cmat_add, ← cmat_smul]
  congr 1; push_cast; ring


theorem six_ticks_at_nought_minus_two_nought (n : ZMod 4) (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks n) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_ticks_at_nought_minus_two_two (n : ZMod 4) (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks n) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, -2, 2⟩ =
      ⟨-v.x + v.y, v.r + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_at_nought_nought_two_with_the_link (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 2⟩ =
      ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, -v.r - v.x + v.y + v.z, v.r - v.x - v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, iPow_one_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem with_the_link_nine_ticks_leave_minus_two_i_times_two_plus_i_times_the_part_with_the_axis_against_the_axis_at_the_undoing_place
    (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough (APFOne.Quarter.witnessLinks 1) nineTicks
      (onlyAt ⟨0, 0, 0⟩ v) undoPlace) =
    ⟨0, 0, 4 * v.r + 2 * v.x + 2 * v.y + 4 * v.z, -2 * v.r + 4 * v.x - 4 * v.y + 2 * v.z⟩ := by
  rw [nine_ticks_are_six_then_three]
  simp only [undoPlace, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, V3.mk.injEq]
  norm_num
  rw [six_ticks_at_nought_minus_two_nought, six_ticks_at_nought_minus_two_two,
    six_ticks_at_nought_nought_two_with_the_link,
    with_one_link_of_count_one_six_ticks_act_at_the_origin_by_fluxNum]
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, fluxNum]
  ext <;> simp <;> ring

theorem three_ticks_bring_the_part_against_the_axis_from_the_undoing_place_to_the_origin_turned_over
    (n : ZMod 4) (a b : ℤ) :
    APFPaper6.MarkWorld.partOn true (runThrough (APFOne.Quarter.witnessLinks n) threeTicks
      (onlyAt undoPlace ⟨0, 0, a, b⟩) ⟨0, 0, 0⟩) = ⟨-a, -b, 0, 0⟩ := by
  simp only [threeTicks, runThrough, undoPlace, tickThrough, APFOne.Quarter.witnessLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem with_the_link_the_undoing_loop_word_multiplies_the_part_with_the_axis_by_minus_four_plus_two_i
    (ψ : V3 → Num4) :
    runThrough (APFOne.Quarter.witnessLinks 1) undoWord ψ =
      onlyAt ⟨0, 0, 0⟩ (minusFourPlusTwoI (APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩))) := by
  simp only [undoWord, runThrough_append, runThrough_one_making]
  set v := APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩) with hv
  have h9 := with_the_link_nine_ticks_leave_minus_two_i_times_two_plus_i_times_the_part_with_the_axis_against_the_axis_at_the_undoing_place v
  have hy : v.y = 0 := by simp [hv, APFPaper6.MarkWorld.partOn]
  have hz : v.z = 0 := by simp [hv, APFPaper6.MarkWorld.partOn]
  rw [h9, hy, hz, three_ticks_bring_the_part_against_the_axis_from_the_undoing_place_to_the_origin_turned_over]
  congr 1
  simp only [minusFourPlusTwoI, hy, hz]
  ext <;> simp <;> ring

theorem partOn_true_minusFourPlusTwoI_partOn_true (q : Num4) :
    APFPaper6.MarkWorld.partOn true (minusFourPlusTwoI (APFPaper6.MarkWorld.partOn true q)) =
      minusFourPlusTwoI (APFPaper6.MarkWorld.partOn true q) := by
  simp [minusFourPlusTwoI, APFPaper6.MarkWorld.partOn]

theorem with_the_link_the_undoing_loop_word_n_times_over_multiplies_by_minus_four_plus_two_i_n_times
    (n : ℕ) (v : Num4) :
    runThrough (APFOne.Quarter.witnessLinks 1) (undoPow n)
        (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) =
      onlyAt ⟨0, 0, 0⟩ (minusFourPlusTwoI^[n] (APFPaper6.MarkWorld.partOn true v)) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have e : undoPow (n + 1) = undoWord ++ undoPow n := by
      simp [undoPow, List.replicate_succ, List.flatten_cons]
    rw [e, runThrough_append, with_the_link_the_undoing_loop_word_multiplies_the_part_with_the_axis_by_minus_four_plus_two_i]
    have h0 : onlyAt (⟨0, 0, 0⟩ : V3) (APFPaper6.MarkWorld.partOn true v) ⟨0, 0, 0⟩ =
        APFPaper6.MarkWorld.partOn true v := by simp [onlyAt]
    rw [h0]
    have h1 := ih (minusFourPlusTwoI (APFPaper6.MarkWorld.partOn true (APFPaper6.MarkWorld.partOn true v)))
    have hpp : APFPaper6.MarkWorld.partOn true (APFPaper6.MarkWorld.partOn true v) =
        APFPaper6.MarkWorld.partOn true v := by simp [APFPaper6.MarkWorld.partOn]
    rw [hpp, partOn_true_minusFourPlusTwoI_partOn_true] at h1
    rw [hpp, h1, Function.iterate_succ_apply]

open Complex in
theorem the_first_part_of_minusFourPlusTwoI (q : Num4) :
    APFSib.Place.cpart (minusFourPlusTwoI q) 0 = (-4 + 2 * I) * APFSib.Place.cpart q 0 := by
  apply Complex.ext
  · simp [APFSib.Place.cpart, minusFourPlusTwoI]
  · simp [APFSib.Place.cpart, minusFourPlusTwoI]; ring

open Complex in
theorem the_first_part_after_n_undoing_loops (n : ℕ) (q : Num4) :
    APFSib.Place.cpart (minusFourPlusTwoI^[n] q) 0 = (-4 + 2 * I) ^ n * APFSib.Place.cpart q 0 := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', the_first_part_of_minusFourPlusTwoI, ih, pow_succ]
    ring

open Complex in
theorem minus_four_plus_two_i_squared_is_twenty_times_the_inverse_turn :
    (-4 + 2 * I) ^ 2 = 20 * APFSib.ThreeFourFive.z⁻¹ := by
  rw [APFSib.ThreeFourFive.z, inv_div]
  have h : (3 + 4 * I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  field_simp
  ring_nf
  rw [Complex.I_sq, show I ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
  ring

theorem with_the_link_two_loops_then_two_undoing_loops_give_a_hundred_times_the_part (v : Num4) :
    runThrough (APFOne.Quarter.witnessLinks 1) (loopPow 2 ++ undoPow 2)
        (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) =
      onlyAt ⟨0, 0, 0⟩ ⟨100 * v.r, 100 * v.x, 0, 0⟩ := by
  rw [runThrough_append, with_the_link_the_loop_word_n_times_over_multiplies_the_part_with_the_axis_by_two_plus_i_n_times,
    ← partOn_true_iterate_twoPlusI,
    with_the_link_the_undoing_loop_word_n_times_over_multiplies_by_minus_four_plus_two_i_n_times]
  congr 1
  simp [Function.iterate_succ, minusFourPlusTwoI, twoPlusI, APFPaper6.MarkWorld.partOn]
  constructor <;> ring


open Complex in
theorem every_integer_count_of_the_three_four_five_turn_is_the_action_of_a_run_of_the_world (m : ℤ) :
    ∃ (l : List OneStep) (s : ℝ), 0 < s ∧ ∀ v : Num4, ∃ w : Num4,
      runThrough (APFOne.Quarter.witnessLinks 1) l (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) =
        onlyAt ⟨0, 0, 0⟩ w ∧
      APFSib.Place.cpart w 0 = (s : ℂ) * APFSib.ThreeFourFive.z ^ m *
        APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · refine ⟨loopPow (2 * k), (5 : ℝ) ^ k, by positivity, fun v => ⟨twoPlusI^[2 * k] (APFPaper6.MarkWorld.partOn true v), ?_, ?_⟩⟩
    · exact (with_the_link_the_loop_word_twice_n_times_over_turns_the_part_with_the_axis_by_n_counts_of_the_three_four_five_turn k v).1
    · rw [(with_the_link_the_loop_word_twice_n_times_over_turns_the_part_with_the_axis_by_n_counts_of_the_three_four_five_turn k v).2,
        zpow_natCast]; push_cast; ring
  · refine ⟨undoPow (2 * k), (20 : ℝ) ^ k, by positivity, fun v => ⟨minusFourPlusTwoI^[2 * k] (APFPaper6.MarkWorld.partOn true v),
      with_the_link_the_undoing_loop_word_n_times_over_multiplies_by_minus_four_plus_two_i_n_times _ _, ?_⟩⟩
    rw [the_first_part_after_n_undoing_loops, pow_mul, minus_four_plus_two_i_squared_is_twenty_times_the_inverse_turn,
      mul_pow, zpow_neg, zpow_natCast, inv_pow]
    push_cast; ring

open Complex in
theorem the_action_of_a_run_on_the_plane_is_a_positive_multiple_of_the_matrix_of_its_turn
    (s : ℝ) (u : ℂ) (w q : Num4) (h : APFSib.Place.cpart w 0 = (s : ℂ) * u * APFSib.Place.cpart q 0) :
    planeOf w = (s • cmat u) *ᵥ planeOf q := by
  rw [planeOf_eq, planeOf_eq, h, ← cmat_smul, cmat_mulVec]

open Complex in
/-- Clause 16 on the world's word: near the identity some run acts by a positive multiple of a turn that is one
plus t times the quarter turn to first order, with t as small as wanted. -/
theorem clause_16_on_the_worlds_word (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) :
    ∃ (l : List OneStep) (s t : ℝ), 0 < s ∧ 0 < t ∧ t < eps ∧
      ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 ∧
      ∀ v : Num4, ∃ w : Num4,
        runThrough (APFOne.Quarter.witnessLinks 1) l (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) =
          onlyAt ⟨0, 0, 0⟩ w ∧
        planeOf w = (s • cmat (exp (t * I))) *ᵥ planeOf (APFPaper6.MarkWorld.partOn true v) := by
  obtain ⟨m, t, ht0, hte, hm, hfirst⟩ :=
    APFSib.Circle.near_the_identity_the_counts_are_i_times_a_small_angle_to_first_order eps he he1
  obtain ⟨l, s, hs, hl⟩ := every_integer_count_of_the_three_four_five_turn_is_the_action_of_a_run_of_the_world m
  refine ⟨l, s, t, hs, ht0, hte, by rw [← hm]; exact hfirst, fun v => ?_⟩
  obtain ⟨w, hw1, hw2⟩ := hl v
  exact ⟨w, hw1, the_action_of_a_run_on_the_plane_is_a_positive_multiple_of_the_matrix_of_its_turn s _ w _
    (by rw [hw2, hm])⟩

open Complex in
/-- Clause 17 on the world's word, in matrix form: for every rotation of the plane and every fineness, some run
acts by a positive multiple of a matrix each of whose entries is nearer that rotation's than the fineness. -/
theorem clause_17_on_the_worlds_word (phi eps : ℝ) (he : 0 < eps) :
    ∃ (l : List OneStep) (s : ℝ) (u : ℂ), 0 < s ∧ ‖u‖ = 1 ∧
      (∀ i j, |cmat u i j - cmat (exp (phi * I)) i j| < eps) ∧
      ∀ v : Num4, ∃ w : Num4,
        runThrough (APFOne.Quarter.witnessLinks 1) l (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) =
          onlyAt ⟨0, 0, 0⟩ w ∧
        planeOf w = (s • cmat u) *ᵥ planeOf (APFPaper6.MarkWorld.partOn true v) := by
  obtain ⟨hunit, hdense⟩ :=
    APFSib.Circle.the_counts_of_the_three_four_five_turn_are_on_the_circle_and_come_near_every_point_at_any_fineness
  obtain ⟨m, hm⟩ := hdense phi eps he
  obtain ⟨l, s, hs, hl⟩ := every_integer_count_of_the_three_four_five_turn_is_the_action_of_a_run_of_the_world m
  refine ⟨l, s, APFSib.ThreeFourFive.z ^ m, hs, hunit m, fun i j => ?_, fun v => ?_⟩
  · have hre := Complex.abs_re_le_norm (APFSib.ThreeFourFive.z ^ m - exp (phi * I))
    have him := Complex.abs_im_le_norm (APFSib.ThreeFourFive.z ^ m - exp (phi * I))
    simp only [Complex.sub_re, Complex.sub_im] at hre him
    fin_cases i <;> fin_cases j <;> simp [cmat] at hre him ⊢
    all_goals first
      | linarith
      | (rw [show ∀ a b : ℝ, -a + b = -(a - b) from fun a b => by ring, abs_neg]; linarith)
  · obtain ⟨w, hw1, hw2⟩ := hl v
    exact ⟨w, hw1, the_action_of_a_run_on_the_plane_is_a_positive_multiple_of_the_matrix_of_its_turn s _ w _ hw2⟩

/-- Clauses 19 and 20 on the world's word: the matrix of every turn commutes with the quarter turn derived from
the loop word and with every rotation of the plane. -/
theorem clauses_19_and_20_on_the_worlds_word (u c : ℂ) :
    cmat u * cmat Complex.I = cmat Complex.I * cmat u ∧ cmat u * cmat c = cmat c * cmat u := by
  rw [← cmat_mul, ← cmat_mul, ← cmat_mul, ← cmat_mul, mul_comm u, mul_comm u]
  exact ⟨rfl, rfl⟩


open Complex in
/-- The loop word tied in: the quarter turn from four loops, its sign from the link, a second word that undoes it, every integer count
as a run, and clauses 16, 17, 19 and 20 on the world's word. -/
theorem the_loop_word_tied_in_at_the_quarter_turn_its_undoing_and_clauses_16_17_19_and_20 :
    -- the quarter turn on the plane is a twenty-fourth of four loops and seven, so it is in their real algebra
    (cmat (2 + I) ^ 4 + (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (24 : ℝ) • cmat I) ∧
    cmat I ∈ Algebra.adjoin ℝ {cmat (2 + I)} ∧
    (∀ q : Num4, planeOf (iTurn q) = cmat I *ᵥ planeOf q) ∧
    -- with the link of count three it is the quarter turn the other way
    (cmat (2 - I) ^ 4 + (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (24 : ℝ) • cmat (-I)) ∧
    -- two loops then two undoing loops give a hundred times the part
    (∀ v : Num4, runThrough (APFOne.Quarter.witnessLinks 1) (loopPow 2 ++ undoPow 2)
        (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) = onlyAt ⟨0, 0, 0⟩ ⟨100 * v.r, 100 * v.x, 0, 0⟩) ∧
    -- every integer count of the three-four-five turn is a run's action, up to a positive size
    (∀ m : ℤ, ∃ (l : List OneStep) (s : ℝ), 0 < s ∧ ∀ v : Num4, ∃ w : Num4,
      runThrough (APFOne.Quarter.witnessLinks 1) l (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) =
        onlyAt ⟨0, 0, 0⟩ w ∧
      APFSib.Place.cpart w 0 = (s : ℂ) * APFSib.ThreeFourFive.z ^ m *
        APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0) ∧
    -- clauses 19 and 20: every turn's matrix commutes with the quarter turn and with every rotation
    (∀ u c : ℂ, cmat u * cmat I = cmat I * cmat u ∧ cmat u * cmat c = cmat c * cmat u) :=
  ⟨four_loops_and_seven_are_twenty_four_quarter_turns,
    the_quarter_turn_is_in_the_real_algebra_the_loop_word_generates,
    the_quarter_turn_acts_on_the_plane_of_the_part_with_the_axis_by_the_matrix_of_i,
    with_the_link_of_count_three_four_loops_and_seven_are_twenty_four_quarter_turns_the_other_way,
    with_the_link_two_loops_then_two_undoing_loops_give_a_hundred_times_the_part,
    every_integer_count_of_the_three_four_five_turn_is_the_action_of_a_run_of_the_world,
    clauses_19_and_20_on_the_worlds_word⟩

end APFSib.Holonomy

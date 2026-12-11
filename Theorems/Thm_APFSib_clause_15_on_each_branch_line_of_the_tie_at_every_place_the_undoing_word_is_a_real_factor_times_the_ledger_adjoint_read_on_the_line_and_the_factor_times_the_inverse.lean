/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_clause_15_on_each_branch_line_of_the_tie_at_every_place_the_undoing_word_is_a_real_factor_times_the_ledger_adjoint_read_on_the_line_and_the_factor_times_the_inverse
title: Clause 15 on each branch line of the tie at every place under the tube form: each of the two lines the tie's repeat carries into itself on the opposite corners carries a number of norm squared 160; on every joint held on the opposite corners whose corners lie on such a line, the repeat acts by that number and the undoing word of row 76 by the factor over it, which is the factor over 160 (minus 64, 32 or minus 32) times the ledger adjoint of the repeat read on the line; so on each branch line the undoing word is a real factor times the adjoint and the factor times the inverse
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 20:29 Pacific: "What should we do on 15"; this seat's answer (the
 elementary carrier is a single complex line, since Paper 5's W_A is "the two-coordinate completed profile carrier";
 type the branch-line lemma and send the builder the reworded line); the author, 20:30: "Yes". Paper 5's Supplement
 v7.33, the elementary occupied zipper sector (Z2, Z3) and the theorem "Reversible ledger isometry". This seat's
 lemmas (a) and (b) (the note of 20:23). The builder's pass 261 (row 76) and pass 256 (row 68).
status: Theorems about the SUPPLIED world of record under the tube form and two-by-two matrices. No declared input
 is used. Nothing is derived from the inputs.
statement: in words.
 1. The undoing word of row 76 leaves any joint held on the opposite corners.
 2. The corner matrix has a left inverse up to minus 160 at every place, so it is one to one.
 3. On a joint held on the opposite corners, the corner matrix after the undoing word gives the factor times the
    joint, read on the corners.
 4. The ledger adjoint of a map, read on one of its eigenlines, is the conjugate of its number there.
 5. On a branch line (an eigenline of the corner matrix with number lam of norm squared 160), on every joint held on
    the opposite corners whose corners lie on the line: the repeat acts by lam, the undoing word by the factor over
    lam, which is the factor over 160 times lam's conjugate, and lam's conjugate is the adjoint read on the line.
 6. At every place both branch lines are such lines: (1, 0) and (-3 + i, 6) at even first coordinate, (0, 1) and
    (6, -3 + i) at odd, with numbers the sign of the place times -12 - 4i and 12 - 4i, or 12 + 4i and -12 + 4i.
 7. The factor over 160 is minus 64, 32 or minus 32.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. That Paper 5's elementary carrier for the
 tie is a branch line, and not the two-corner plane, is the author's reading; this file types what holds on the
 line. On the line every map that keeps it acts by one number, so the adjoint read there is that number's conjugate,
 and clause 15 holds there up to the real factor; the sign of the factor is the common half turn. On the two-corner
 plane clause 15 is not met by any map (lemma (b)).
-/
import Theorems.Thm_APFSib_one_ways_loop_is_a_ledger_similitude_with_number_five_and_at_the_tie_no_map_is_both_the_adjoint_and_an_inverse_up_to_a_factor_so_the_isometry_holds_on_each_branch_line_only
import Theorems.Thm_APFOne_at_every_place_through_the_tie_an_undoing_word_of_two_segments_undoes_the_repeat_in_either_order_up_to_a_real_factor_so_clause_14_reaches_the_tie_at_every_place

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place APFSib.TieCorners

namespace APFSib.TieBranches

theorem toC_gainPair_false_off_the_corners (X : APFPaper6.TwoWays.Joint2) :
    toC (APFPaper6.TwoWaysGrid.gainPair false X) (0, 0) = 0 ∧ toC (APFPaper6.TwoWaysGrid.gainPair false X) (1, 1) = 0 := by
  constructor <;> simp [toC, cpart, APFPaper6.TwoWaysGrid.gainPair, Complex.ext_iff]

/-- The undoing word leaves any joint held on the opposite corners. -/
theorem the_undoing_word_leaves_the_joint_on_the_opposite_corners (p : V3) (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TieUndoEvery.tieUndoAt p J) (0, 0) = 0 ∧ toC (APFOne.TieUndoEvery.tieUndoAt p J) (1, 1) = 0 :=
  toC_gainPair_false_off_the_corners _

/-- The corner matrix has a left inverse up to minus 160 at every place. -/
theorem the_corner_matrix_has_a_left_inverse_up_to_minus_160 (p : V3) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℂ, N * cornerRepeat p = (-160 : ℂ) • 1 := by
  have hs : APFOne.TieEvery.tieSign p * APFOne.TieEvery.tieSign p = 1 := by
    unfold APFOne.TieEvery.tieSign; split_ifs <;> norm_num
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx
  · refine ⟨APFOne.TieEvery.tieSign p • !![12 - 4 * I, 12 - 4 * I; 0, -12 - 4 * I], ?_⟩
    rw [show cornerRepeat p = APFOne.TieEvery.tieSign p • !![-12 - 4 * I, -12 + 4 * I; 0, 12 - 4 * I] by
      simp [cornerRepeat, hx], smul_mul_smul_comm, hs, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;>
      ring
  · have hx' : ¬ p.x % 2 = 0 := by omega
    refine ⟨APFOne.TieEvery.tieSign p • !![12 + 4 * I, 0; -12 + 4 * I, -12 + 4 * I], ?_⟩
    rw [show cornerRepeat p = APFOne.TieEvery.tieSign p • !![-12 + 4 * I, 0; 12 - 4 * I, 12 + 4 * I] by
      simp [cornerRepeat, hx'], smul_mul_smul_comm, hs, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;>
      ring

theorem the_corner_matrix_is_one_to_one (p : V3) (w : Fin 2 → ℂ) (h : cornerRepeat p *ᵥ w = 0) : w = 0 := by
  obtain ⟨N, hN⟩ := the_corner_matrix_has_a_left_inverse_up_to_minus_160 p
  have e := congrArg (fun u => N *ᵥ u) h
  simp only [Matrix.mulVec_mulVec, hN, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  exact (smul_eq_zero.1 e).resolve_left (by norm_num)

/-- The ledger adjoint of a map, read on one of its eigenlines, is the conjugate of the eigenvalue. -/
theorem the_adjoint_read_on_an_eigenline (R : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (lam : ℂ)
    (hv : R *ᵥ v = lam • v) : star v ⬝ᵥ (Rᴴ *ᵥ v) = (starRingEnd ℂ) lam * (star v ⬝ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hv, star_smul, smul_dotProduct, smul_eq_mul]
  rfl

/-- On a joint held on the opposite corners, the tie's repeat after the undoing word leaves the factor times the
joint, read on the corners through the corner matrix. -/
theorem the_corner_matrix_after_the_undoing_word (p : V3) (J : APFPaper6.TwoWays.Joint2) (h0 : toC J (0, 0) = 0)
    (h1 : toC J (1, 1) = 0) :
    cornerRepeat p *ᵥ cornersOf (APFOne.TieUndoEvery.tieUndoAt p J) = APFOne.TieUndoEvery.undoFactorAt p • cornersOf J := by
  obtain ⟨u0, u1⟩ := the_undoing_word_leaves_the_joint_on_the_opposite_corners p J
  rw [← the_tie_repeat_acts_on_the_opposite_corners_by_its_corner_matrix p _ u0 u1]
  obtain ⟨e1, e2, -, -⟩ :=
    (APFOne.TieUndoEvery.at_every_place_through_the_tie_an_undoing_word_undoes_the_repeat_up_to_a_real_factor).2.2.2.1
      p J h0 h1
  funext i
  fin_cases i
  · simp only [cornersOf, Pi.smul_apply, smul_eq_mul]; exact e1
  · simp only [cornersOf, Pi.smul_apply, smul_eq_mul]; exact e2

/-- On a branch line: if v is an eigenline of the corner matrix with number lam of norm squared 160, then on every
joint held on the opposite corners whose corners lie on that line, the repeat acts by lam and the undoing word by
the factor over lam; the factor over lam is the factor over 160 times lam's conjugate; and the ledger adjoint of the
repeat, read on the line, is lam's conjugate. So on the line the undoing word is the factor over 160 times the
adjoint and the factor times the inverse. -/
theorem on_a_branch_line (p : V3) (v : Fin 2 → ℂ) (lam : ℂ) (hv : cornerRepeat p *ᵥ v = lam • v)
    (hlam : Complex.normSq lam = 160) (J : APFPaper6.TwoWays.Joint2) (h0 : toC J (0, 0) = 0) (h1 : toC J (1, 1) = 0)
    (t : ℂ) (hJ : cornersOf J = t • v) :
    cornersOf (APFOne.TieEvery.tieRepeatAt p J) = (lam * t) • v ∧
    cornersOf (APFOne.TieUndoEvery.tieUndoAt p J) = (APFOne.TieUndoEvery.undoFactorAt p / lam * t) • v ∧
    APFOne.TieUndoEvery.undoFactorAt p / lam = APFOne.TieUndoEvery.undoFactorAt p / 160 * (starRingEnd ℂ) lam ∧
    star v ⬝ᵥ ((cornerRepeat p)ᴴ *ᵥ v) = (starRingEnd ℂ) lam * (star v ⬝ᵥ v) := by
  have hl0 : lam ≠ 0 := by
    intro h; rw [h, map_zero] at hlam; norm_num at hlam
  have hconj : lam * (starRingEnd ℂ) lam = 160 := by
    rw [Complex.mul_conj, hlam]; norm_num
  refine ⟨?_, ?_, ?_, the_adjoint_read_on_an_eigenline _ v lam hv⟩
  · rw [the_tie_repeat_acts_on_the_opposite_corners_by_its_corner_matrix p J h0 h1, hJ, Matrix.mulVec_smul, hv,
      smul_smul, mul_comm]
  · apply eq_of_sub_eq_zero
    apply the_corner_matrix_is_one_to_one p
    rw [Matrix.mulVec_sub, the_corner_matrix_after_the_undoing_word p J h0 h1, hJ, Matrix.mulVec_smul, hv, smul_smul,
      smul_smul, sub_eq_zero]
    congr 1
    field_simp
  · rw [div_eq_iff hl0, mul_assoc, mul_comm ((starRingEnd ℂ) lam) lam, hconj]
    ring

open Complex in
/-- Clause 15 on each branch line at every place: each of the corner matrix's two branch lines, at even and at odd
first coordinate, carries a number of norm squared 160, and on every joint held on the opposite corners whose
corners lie on the line, the repeat acts by that number and the undoing word by the factor over it, which is the
factor over 160 times the number's conjugate, the ledger adjoint read on the line. -/
theorem clause_15_on_each_branch_line_at_every_place (p : V3) (v : Fin 2 → ℂ) (lam : ℂ)
    (hb : (p.x % 2 = 0 ∧ ((v = ![1, 0] ∧ lam = APFOne.TieEvery.tieSign p * (-12 - 4 * I)) ∨
        (v = ![-3 + I, 6] ∧ lam = APFOne.TieEvery.tieSign p * (12 - 4 * I)))) ∨
      (p.x % 2 = 1 ∧ ((v = ![0, 1] ∧ lam = APFOne.TieEvery.tieSign p * (12 + 4 * I)) ∨
        (v = ![6, -3 + I] ∧ lam = APFOne.TieEvery.tieSign p * (-12 + 4 * I))))) :
    cornerRepeat p *ᵥ v = lam • v ∧ Complex.normSq lam = 160 ∧
    ∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 → ∀ t : ℂ, cornersOf J = t • v →
      cornersOf (APFOne.TieEvery.tieRepeatAt p J) = (lam * t) • v ∧
      cornersOf (APFOne.TieUndoEvery.tieUndoAt p J) = (APFOne.TieUndoEvery.undoFactorAt p / lam * t) • v ∧
      APFOne.TieUndoEvery.undoFactorAt p / lam = APFOne.TieUndoEvery.undoFactorAt p / 160 * (starRingEnd ℂ) lam ∧
      star v ⬝ᵥ ((cornerRepeat p)ᴴ *ᵥ v) = (starRingEnd ℂ) lam * (star v ⬝ᵥ v) := by
  obtain ⟨he, ho, hs, n1, n2, n3, n4, -, -⟩ := the_two_branches_at_every_place p
  have key : cornerRepeat p *ᵥ v = lam • v ∧ Complex.normSq lam = 160 := by
    rcases hb with ⟨hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(he hx).1, by rw [Complex.normSq_mul, hs, n1, one_mul]⟩
    · exact ⟨(he hx).2.1, by rw [Complex.normSq_mul, hs, n2, one_mul]⟩
    · exact ⟨(ho hx).1, by rw [Complex.normSq_mul, hs, n4, one_mul]⟩
    · exact ⟨(ho hx).2.1, by rw [Complex.normSq_mul, hs, n3, one_mul]⟩
  exact ⟨key.1, key.2, fun J h0 h1 t hJ => on_a_branch_line p v lam key.1 key.2 J h0 h1 t hJ⟩

/-- The factor over 160, by class: minus 64, 32 or minus 32. -/
theorem the_factor_over_160 (p : V3) :
    APFOne.TieUndoEvery.undoFactorAt p / 160 = -64 ∨ APFOne.TieUndoEvery.undoFactorAt p / 160 = 32 ∨
      APFOne.TieUndoEvery.undoFactorAt p / 160 = -32 := by
  rcases (APFOne.TieUndoEvery.at_every_place_through_the_tie_an_undoing_word_undoes_the_repeat_up_to_a_real_factor).2.2.2.2
      p with h | h | h <;> rw [h] <;> norm_num

end APFSib.TieBranches

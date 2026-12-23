/-
name: APFSib_every_finite_family_of_matrices_whose_squares_sum_to_the_unit_is_approached_by_the_branches_of_one_event_that_returns_just_what_was_there
title: Every finite family of matrices whose squares sum to the unit is approached by the branches of one event that returns just what was there
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 every_family_is_approached: for any continuous measure of the error and any bound above nought, there is one event, measured against L runs that do nothing, whose
 first branches are that near to the family, whose further branches are together as small as asked, and which returns just what was there.
note: No bound is given on how many runs a nearness takes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatAFamilyLeavesOverHowLargeAMatrixIsAndByHowMuchADiagonalRules
import Theorems.Thm_APFSib_a_self_adjoint_whole_number_matrix_ruled_by_its_diagonal_is_a_sum_of_squares_of_merged_runs
import Definitions.Def_APFSib_TheSummedSquaresOfAnEventsBranchesAndWhatIsSuchASum

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n r : ℕ}

theorem backOf_squares (L : ℕ) (E : Event n) : backOf 1 L E = ((L : ℂ) ^ 2)⁻¹ • squares E := by
  rw [backOf, squares]; congr 1; push_cast; rw [one_mul, one_div]

theorem squares_ofFn (S : Fin r → Branch n) : squares (List.ofFn S) = ∑ i, (runNum (S i))ᴴ * runNum (S i) := by
  rw [squares, List.map_ofFn, List.sum_ofFn]; rfl

theorem over_continuous : Continuous (over (n := n) (r := r)) := by
  unfold over
  refine continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)
  exact ((continuous_apply i).matrix_conjTranspose).matrix_mul (continuous_apply i)

theorem bulk_continuous : Continuous (bulk (n := n)) := by
  unfold bulk
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (continuous_apply_apply a b).norm

theorem rules_continuous (i : Fin n) : Continuous (rules (n := n) i) := by
  unfold rules
  refine (Complex.continuous_re.comp (continuous_apply_apply i i)).sub (continuous_finsetSum _ fun j _ => ?_)
  exact (Complex.continuous_re.comp (continuous_apply_apply i j)).abs.add (Complex.continuous_im.comp (continuous_apply_apply i j)).abs

/-- **2. Every finite family of matrices whose squares sum to the unit is approached by one event's branches,** as near as any
continuous measure of the error asks. The event returns exactly what was there. Its further branches are as small as asked. -/
theorem every_family_is_approached (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (err : (Fin r → Matrix (Fin n) (Fin n) ℂ) → ℝ) (cont : Continuous err) (h0 : err K = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (L : ℕ) (S : Fin r → Branch n) (X : Event n), 1 ≤ L ∧ backOf 1 L (List.ofFn S ++ X) = 1 ∧
      err (fun i => (L : ℂ)⁻¹ • runNum (S i)) < δ ∧ bulk (backOf 1 L X) < δ := by
  -- shrink the family a little, so that something is left over
  have overt : ∀ t : ℝ, over (fun i => (t : ℂ) • K i) = ((1 - t ^ 2 : ℝ) : ℂ) • 1 := fun t => by
    have : ∀ i, ((t : ℂ) • K i)ᴴ * ((t : ℂ) • K i) = ((t : ℂ) ^ 2) • ((K i)ᴴ * K i) := fun i => by
      rw [conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, sq]
    rw [over]; simp only [this]
    rw [← Finset.smul_sum, hK]; push_cast; rw [sub_smul, one_smul]
  obtain ⟨t, t0, t1, ht, hb⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ err (fun i => (t : ℂ) • K i) < δ ∧ bulk (over fun i => (t : ℂ) • K i) < δ := by
    have c : Continuous fun t : ℝ => fun i => (t : ℂ) • K i := continuous_pi fun i => Complex.continuous_ofReal.smul continuous_const
    have c1 := (cont.comp c).tendsto 1
    have c2 := (bulk_continuous.comp (over_continuous.comp c)).tendsto 1
    have e1 : (err ∘ fun t : ℝ => fun i => (t : ℂ) • K i) 1 < δ := by simp [h0, hδ]
    have e2 : (bulk ∘ over ∘ fun t : ℝ => fun i => (t : ℂ) • K i) 1 < δ := by
      simp only [Function.comp, overt]; simp [bulk, hδ]
    have ev := (((c1.eventually (gt_mem_nhds e1)).and (c2.eventually (gt_mem_nhds e2))).and (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    have hu : Filter.Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨k, ⟨a, b⟩, c⟩ := (hu.eventually ev).exists
    exact ⟨_, c, sub_lt_self _ (by positivity), a, b⟩
  -- round to Gaussian whole numbers, finer and finer
  let G : ℕ → Fin r → Matrix (Fin n) (Fin n) GaussianInt := fun m i => of fun a b =>
    ⟨round ((m : ℝ) * ((t : ℂ) • K i) a b |>.re), round ((m : ℝ) * ((t : ℂ) • K i) a b |>.im)⟩
  let B : ℕ → Fin r → Matrix (Fin n) (Fin n) ℂ := fun m i => (m : ℂ)⁻¹ • (G m i).map GaussianInt.toComplex
  have lim : Filter.Tendsto B Filter.atTop (nhds fun i => (t : ℂ) • K i) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have := (tendsto_pi_nhds.1 (tendsto_rounded (fun _ : Fin 1 => ((t : ℂ) • K i) a b))) 0
    simpa [B, G] using this
  have pos : ∀ i : Fin n, 0 < rules i (over fun i => (t : ℂ) • K i) := fun i => by
    rw [overt, rules, Finset.sum_eq_zero fun j hj => by simp [one_apply_ne (Finset.ne_of_mem_erase hj).symm]]
    have : t ^ 2 < 1 := by nlinarith
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]; linarith
  have ev := (((cont.tendsto _).comp lim).eventually (gt_mem_nhds ht)).and
    ((((bulk_continuous.comp over_continuous).tendsto _).comp lim).eventually (gt_mem_nhds hb))
  have ev' := (ev.and (Filter.eventually_all.2 fun i : Fin n =>
    ((((rules_continuous i).comp over_continuous).tendsto _).comp lim).eventually (lt_mem_nhds (pos i)))).and (Filter.eventually_gt_atTop 0)
  obtain ⟨m, ⟨⟨herr, hbulk⟩, hrule⟩, hm⟩ := ev'.exists
  simp only [Function.comp] at herr hbulk hrule
  have m0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  -- what is left over, as whole numbers
  let h : Matrix (Fin n) (Fin n) GaussianInt := ((m : GaussianInt) ^ 2) • 1 - ∑ i, (G m i)ᴴ * G m i
  have hh : h.map GaussianInt.toComplex = ((m : ℂ) ^ 2) • over (B m) := by
    have a : h.map GaussianInt.toComplex = ((m : ℂ) ^ 2) • 1 - ∑ i, ((G m i).map GaussianInt.toComplex)ᴴ * (G m i).map GaussianInt.toComplex := by
      have f : ∀ M : Matrix (Fin n) (Fin n) GaussianInt, M.map GaussianInt.toComplex = GaussianInt.toComplex.mapMatrix M := fun _ => rfl
      rw [f, map_sub, map_sum]
      congr 1
      · ext a b; simp [one_apply]; split_ifs <;> simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, ← f, ← f, conjTranspose_map _ toComplex_semiconj]
    rw [a, over, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B]
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_smul, star_inv₀, Complex.star_def, Complex.conj_natCast]
    rw [show (m : ℂ) ^ 2 * ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) = 1 by field_simp, one_smul]
  have sa : hᴴ = h := by
    simp only [h]
    rw [conjTranspose_sub, conjTranspose_sum, conjTranspose_smul, conjTranspose_one]
    congr 1
    · congr 1; simp
    · exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have ent : ∀ i j, ((h i j).re : ℝ) = m ^ 2 * (over (B m) i j).re ∧ ((h i j).im : ℝ) = m ^ 2 * (over (B m) i j).im := fun i j => by
    have e : (h i j).toComplex = ((m ^ 2 : ℝ) : ℂ) * over (B m) i j := by
      have := congrFun (congrFun hh i) j
      rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]; push_cast; rfl
    constructor
    · rw [← Complex.re_ofReal_mul, ← e]; simp
    · rw [← Complex.im_ofReal_mul, ← e]; simp
  have dom : ∀ i, ((∑ j ∈ Finset.univ.erase i, heft (h i j) : ℕ) : ℤ) ≤ (h i i).re := fun i => by
    have a : (((∑ j ∈ Finset.univ.erase i, heft (h i j) : ℕ) : ℤ) : ℝ) ≤ ((h i i).re : ℝ) := by
      have b : ∀ j, ((heft (h i j) : ℕ) : ℝ) = m ^ 2 * (|(over (B m) i j).re| + |(over (B m) i j).im|) := fun j => by
        rw [heft, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, (ent i j).1, (ent i j).2, abs_mul, abs_mul,
          abs_of_pos (pow_pos mr 2)]; ring
      have r := hrule i
      rw [rules] at r
      rw [Int.cast_natCast, Nat.cast_sum]; simp only [b]
      rw [← Finset.mul_sum, (ent i i).1]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos mr 2).le
    exact_mod_cast a
  obtain ⟨X, hX⟩ := (ruled_by_its_diagonal h sa dom).add (ruled_by_its_diagonal h sa dom)
  choose S hS using fun i => every_doubled_map_is_a_familys ((2 : GaussianInt) • G m i)
  have hS' : ∀ i, runNum (S i) = ((4 * m : ℕ) : ℂ) • B m i := fun i => by
    rw [hS, two_smul ℤ]
    simp only [B]; rw [smul_smul, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ m0, mul_one]
    ext a b; simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [map_ofNat]; push_cast; ring
  have L0 : ((4 * m : ℕ) : ℂ) ≠ 0 := by push_cast; exact mul_ne_zero (by norm_num) m0
  have bX : backOf 1 (4 * m) X = over (B m) := by
    rw [backOf_squares, hX, hh]
    rw [← add_smul, smul_smul, smul_smul, smul_smul]
    rw [show (((4 * m : ℕ) : ℂ) ^ 2)⁻¹ * 4 * (2 + 2) * (m : ℂ) ^ 2 = 1 by push_cast; field_simp; norm_num, one_smul]
  refine ⟨4 * m, S, X, by omega, ?_, ?_, by rw [bX]; exact hbulk⟩
  · rw [backOf_append, bX, backOf_squares, squares_ofFn, Finset.smul_sum, over]
    have : ∀ i, (((4 * m : ℕ) : ℂ) ^ 2)⁻¹ • ((runNum (S i))ᴴ * runNum (S i)) = (B m i)ᴴ * B m i := fun i => by
      rw [hS', conjTranspose_smul, smul_mul_smul_comm, smul_smul, Complex.star_def, Complex.conj_natCast]
      rw [show (((4 * m : ℕ) : ℂ) ^ 2)⁻¹ * (((4 * m : ℕ) : ℂ) * ((4 * m : ℕ) : ℂ)) = 1 by rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 L0)], one_smul]
    simp only [this]; abel
  · have : (fun i => ((4 * m : ℕ) : ℂ)⁻¹ • runNum (S i)) = B m := by
      funext i; rw [hS', smul_smul, inv_mul_cancel₀ L0, one_smul]
    rw [this]; exact herr

end APFSib.ClosingOnTheOccupant

/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies
title: K2 on tallies over the Gaussian integers: K2's ends restated without the master's two-ended score, state or
 scores; runs told apart, the order, and the soundness read on tallies
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 08:56 ("yes"), to Sib's question of about 08:48: start the K2 restatement over
 ℚ(i). The builder's MSG 330 (08:52), item 1: K2's ends restated on S's raw form over ℚ(i), the step before record
 165 can be walked out, under R 181. Used, from the master: the runs of ring knocks and ring exchanges (RMove, rmat,
 ract); a run's walk back and undo (rwalkBack, rundo); the phase-blind record (PhaseRecord); from clause 7 on n
 rings, proj_eq, ract_unitary and mulVec_single_one'; from clause 11 on n rings, the_form_of_a_self_adjoint_matrix_is_real.
status: PROVED (standard axioms). No definitions.
statement: in words. A number is a Gaussian integer on each ring; readZ x E is the state at x reading E, sizeZ x its
 reading of the unit, readQ x E their ratio.
 1. (Readout end.) A map every two-ended score reads as nought is nought; every map, doubled, is a whole combination
    of runs; a run's adjoint is its walk back; the ratio reading is blind to every nonzero Gaussian factor.
 2. (Clause 7.) On n ≥ 1 rings, two runs are told apart by states at Gaussian-integer numbers and Gaussian-integer
    effects exactly when they differ by more than a Gaussian unit (1, i, -1, -i).
 3. (Clause 9.) The unit is the only self-adjoint map every state reads as its size; a number's size is the sum of
    its rings' norms, nought just when the number is; the unit's ratio reading is one.
 4. (Clause 10.) Every reading at a number is a phase-blind record.
 5. (Clause 11.) A Gaussian-integer map is positive exactly when it is self-adjoint and every state at a
    Gaussian-integer number reads it at least nought (by rounding: every number is a limit of whole numbers over m).
 6. (Soundness.) An effect read between nought and the size is between nought and the unit; a measurement of
    effects every state reads at least nought, summing to the unit, is sound.
 7. the_K2_ends_on_tallies collects 1 to 6.
note: What it shows. K2's ends hold stated on held tallies' numbers, with every reading a whole number and the
 reading of record their ratio, and none of the statements or proofs names the master's twoEnded, state or scores.
 The positivity in 5 and 6 is read in the complex numbers, as their closure. It does not show: that record 165
 leaves the count (that is the count walk's and the author's question; the walk may find record 165's content in
 what is used); that S's raw form is this one; that these restated ends are K2's ends of record. Clause 7's phase
 is a Gaussian unit, not a complex phase. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2OnTalliesTheRunsAsMapsOfGaussianIntegersTheTwoEndedScoreAStatesReadingTheSizeAndTheRatioReadingOfANumber
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Definitions.Def_APFOccupant_UnderPaper5sRouteTheNumberAsAGaussianModuleTheRingMovesAsLinearMapsARunsActionWalkingBackAPhaseBlindRecordAndReadoutEquivalenceByRecords
import Theorems.Thm_APFSib_K2_clause_7_on_n_rings_two_runs_are_told_apart_by_a_completed_context_exactly_when_they_differ_by_more_than_a_common_phase_and_states_alone_do_not_separate
import Theorems.Thm_APFSib_K2_clause_11_on_n_rings_states_determine_the_order_an_effect_every_state_reads_between_nought_and_its_size_lies_between_nought_and_the_unit_and_measurements_are_sound
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace APFSib.K2OnTallies

open APFOccupant.RingWordsSpread APFSib.K2Readout Matrix
open scoped ComplexOrder

variable {n : ℕ}

theorem star_single (i : Fin n) (v : GaussianInt) :
    star (Pi.single i v : Fin n → GaussianInt) = Pi.single i (star v) := by
  funext a
  by_cases h : a = i
  · subst h; simp
  · simp [h]

theorem scoreZ_add_in (x x' y : Fin n → GaussianInt) (X : Matrix (Fin n) (Fin n) GaussianInt) :
    scoreZ (x + x') y X = scoreZ x y X + scoreZ x' y X := by
  simp [scoreZ, mulVec_add, dotProduct_add]

theorem scoreZ_add_out (x y y' : Fin n → GaussianInt) (X : Matrix (Fin n) (Fin n) GaussianInt) :
    scoreZ x (y + y') X = scoreZ x y X + scoreZ x y' X := by
  have hs : star (y + y') = star y + star y' := by funext k; simp [star_add]
  rw [scoreZ, scoreZ, scoreZ, hs, add_dotProduct, Zsqrtd.re_add]

theorem scoreZ_sub_map (x y : Fin n → GaussianInt) (X X' : Matrix (Fin n) (Fin n) GaussianInt) :
    scoreZ x y (X - X') = scoreZ x y X - scoreZ x y X' := by
  simp [scoreZ, sub_mulVec, dotProduct_sub]

theorem scoreZ_single (i j : Fin n) (u v : GaussianInt) (X : Matrix (Fin n) (Fin n) GaussianInt) :
    scoreZ (Pi.single j u) (Pi.single i v) X = (star v * (X i j * u)).re := by
  rw [scoreZ, star_single, single_dotProduct]
  congr 2
  simp [mulVec, dotProduct, Pi.single_apply]

theorem readZ_add (p q : Fin n → GaussianInt) (A : Matrix (Fin n) (Fin n) GaussianInt) :
    readZ (p + q) A = scoreZ p p A + scoreZ q p A + scoreZ p q A + scoreZ q q A := by
  simp only [readZ, scoreZ_add_in, scoreZ_add_out]; ring

/-- The two-ended scores on Gaussian integers separate maps. -/
theorem the_score_null_space_on_tallies_is_nought (X : Matrix (Fin n) (Fin n) GaussianInt) :
    (∀ x y, scoreZ x y X = 0) ↔ X = 0 := by
  constructor
  · intro h
    refine Matrix.ext fun i j => ?_
    have h1 := h (Pi.single j 1) (Pi.single i 1)
    have h2 := h (Pi.single j 1) (Pi.single i ⟨0, 1⟩)
    rw [scoreZ_single] at h1 h2
    apply Zsqrtd.ext
    · simpa using h1
    · simpa [Zsqrtd.re_mul] using h2
  · rintro rfl x y
    simp [scoreZ]

/-- A state's reading of a number times `c` is the size of `c` times its reading. -/
theorem readZ_smul (c : GaussianInt) (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt) :
    readZ (c • x) E = c.norm * readZ x E := by
  have hs : star (c • x) = star c • star x := by
    funext k; simp [Pi.smul_apply, star_mul, mul_comm]
  unfold readZ scoreZ
  rw [mulVec_smul, hs, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    show star c * c = (c.norm : GaussianInt) by rw [Zsqrtd.norm_eq_mul_conj, mul_comm]]
  simp [Zsqrtd.re_mul]

/-- Every reading at a number is unchanged by the common knock: a record of phase. -/
theorem every_reading_on_tallies_is_a_record (E : Matrix (Fin n) (Fin n) GaussianInt) (t : ℤ) :
    APFOccupant.Records.PhaseRecord (fun x : APFOccupant.Records.X n => readZ x E = t) := by
  intro y
  simp only
  rw [readZ_smul]
  have : (APFOccupant.Records.iG).norm = 1 := by decide
  rw [this, one_mul]

/-- The ratio reading is blind to every nonzero Gaussian factor: a common scale and a common phase. -/
theorem the_ratio_reading_is_blind_to_a_common_factor (c : GaussianInt) (hc : c ≠ 0) (x : Fin n → GaussianInt)
    (E : Matrix (Fin n) (Fin n) GaussianInt) : readQ (c • x) E = readQ x E := by
  have hN : (c.norm : ℚ) ≠ 0 := by exact_mod_cast (mt GaussianInt.norm_eq_zero.mp hc)
  rw [readQ, readQ, sizeZ, sizeZ, readZ_smul, readZ_smul]
  push_cast
  rw [mul_div_mul_left _ _ hN]

/-- A self-adjoint map that every state reads as nought is nought. -/
theorem a_self_adjoint_map_every_state_reads_as_nought_is_nought (A : Matrix (Fin n) (Fin n) GaussianInt)
    (hA : Aᴴ = A) (h : ∀ x, readZ x A = 0) : A = 0 := by
  have hsym : ∀ a b, A a b = star (A b a) := fun a b => by
    rw [← conjTranspose_apply, hA]
  have hdre : ∀ a, (A a a).re = 0 := fun a => by
    have := h (Pi.single a 1)
    rw [readZ, scoreZ_single] at this
    simpa using this
  have hdim : ∀ a, (A a a).im = 0 := fun a => by
    have := congrArg Zsqrtd.im (hsym a a)
    simp at this
    omega
  have key : ∀ a b, A a b = 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      exact Zsqrtd.ext (by simp [hdre a]) (by simp [hdim a])
    · have h1 := h (Pi.single a 1 + Pi.single b 1)
      have h2 := h (Pi.single a 1 + Pi.single b ⟨0, 1⟩)
      rw [readZ_add] at h1 h2
      simp only [scoreZ_single] at h1 h2
      have e := hsym b a
      have er := congrArg Zsqrtd.re e
      have ei := congrArg Zsqrtd.im e
      simp [Zsqrtd.re_mul, Zsqrtd.im_mul, hdre, hdim] at h1 h2 er ei
      apply Zsqrtd.ext
      · simp; omega
      · simp; omega
  exact Matrix.ext fun a b => key a b

/-- The certain effect: the unit is the only self-adjoint map every state reads as its size. -/
theorem the_certain_effect_on_tallies_is_the_unit (E : Matrix (Fin n) (Fin n) GaussianInt) (hE : Eᴴ = E)
    (h : ∀ x, readZ x E = sizeZ x) : E = 1 := by
  have := a_self_adjoint_map_every_state_reads_as_nought_is_nought (E - 1)
    (by rw [conjTranspose_sub, hE, conjTranspose_one]) (fun x => by
      rw [readZ, scoreZ_sub_map, ← readZ, h x, sizeZ, readZ, sub_self])
  exact sub_eq_zero.mp this

/-! ### The runs over the Gaussian integers -/

theorem ractZ_append (w w' : List (RMove n)) : ractZ (w ++ w') = ractZ w * ractZ w' := by
  induction w with
  | nil => simp [ractZ]
  | cons m w ih => simp [ractZ, ih, Matrix.mul_assoc]

theorem ractZ_rundo (m : RMove n) : ractZ (rundo m) = (rmatZ m)ᴴ := by
  cases m with
  | knock k =>
    simp only [rundo, ractZ, rmatZ, Matrix.mul_one, diagonal_mul_diagonal, diagonal_conjTranspose]
    congr 1
    funext j
    by_cases h : j = k
    · subst h
      simp only [Function.update_self, Pi.star_apply]
      decide
    · simp [Function.update_of_ne h]
  | exch σ =>
    simp only [rundo, ractZ, rmatZ, Matrix.mul_one]
    refine Matrix.ext fun a b => ?_
    simp only [conjTranspose_apply, of_apply]
    by_cases h : a = σ b
    · subst h; simp
    · have h' : ¬ b = σ.symm a := by
        intro hb; apply h; rw [hb]; simp
      simp [h, h']

/-- The adjoint of a run's map is the map of its walk back. -/
theorem the_adjoint_of_a_runs_map_is_its_walk_back (w : List (RMove n)) :
    (ractZ w)ᴴ = ractZ (rwalkBack w) := by
  induction w with
  | nil => simp [ractZ, rwalkBack]
  | cons m w ih => simp [ractZ, rwalkBack, ractZ_append, conjTranspose_mul, ih, ractZ_rundo]

/-- A run's map, carried into the complex numbers, is the run's matrix. -/
theorem ractZ_map (w : List (RMove n)) : (ractZ w).map GaussianInt.toComplex = ract w := by
  induction w with
  | nil => simp [ractZ, ract, Matrix.map_one]
  | cons m w ih =>
    rw [ractZ, ract, Matrix.map_mul, ih]
    congr 1
    cases m with
    | knock k =>
      rw [rmatZ, rmat, APFOccupant.RingWords.D, diagonal_map (map_zero _)]
      congr 1
      funext j
      by_cases h : j = k
      · subst h; simp [GaussianInt.toComplex_def']
      · simp [Function.update_of_ne h]
    | exch σ =>
      ext a b
      simp only [rmatZ, rmat, APFOccupant.RingWords.P, map_apply, of_apply]
      split_ifs <;> simp

/-- Twice a map with one entry one is a difference of two runs. -/
theorem twice_a_single_is_a_difference_of_runs (a b : Fin n) :
    (2 : ℤ) • Matrix.single a b (1 : GaussianInt) = ractZ [RMove.exch (Equiv.swap a b)] -
      ractZ [RMove.exch (Equiv.swap a b), RMove.knock b, RMove.knock b] := by
  ext x y
  · simp only [Matrix.smul_apply, Matrix.sub_apply, ractZ, rmatZ, Matrix.mul_one, mul_apply, of_apply,
      diagonal_mul_diagonal, diagonal_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hx : x = a
    · subst hx
      simp only [Equiv.swap_apply_left]
      by_cases hy : y = b
      · subst hy; simp
      · simp [hy, Ne.symm hy]
    · have hsx : Equiv.swap a b x ≠ b := by
        intro h; apply hx; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h
      by_cases hy : Equiv.swap a b x = y
      · subst hy; simp [Ne.symm hx, hsx]
      · simp [Ne.symm hx, hy, Ne.symm hy]
  · simp only [Matrix.smul_apply, Matrix.sub_apply, ractZ, rmatZ, Matrix.mul_one, mul_apply, of_apply,
      diagonal_mul_diagonal, diagonal_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hx : x = a
    · subst hx
      simp only [Equiv.swap_apply_left]
      by_cases hy : y = b
      · subst hy; simp
      · simp [hy, Ne.symm hy]
    · have hsx : Equiv.swap a b x ≠ b := by
        intro h; apply hx; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h
      by_cases hy : Equiv.swap a b x = y
      · subst hy; simp [Ne.symm hx, hsx]
      · simp [Ne.symm hx, hy, Ne.symm hy]

/-- `i` times a map with one entry one is a whole combination of runs. -/
theorem i_times_a_single_is_runs (a b : Fin n) :
    (⟨0, 1⟩ : GaussianInt) • Matrix.single a b (1 : GaussianInt) =
      ractZ [RMove.exch (Equiv.swap a b), RMove.knock b] - ractZ [RMove.exch (Equiv.swap a b)] +
        Matrix.single a b 1 := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, ractZ, rmatZ, Matrix.mul_one, mul_apply,
    of_apply, diagonal_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, smul_eq_mul]
  by_cases hx : x = a
  · subst hx
    simp only [Equiv.swap_apply_left]
    by_cases hy : y = b
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  · have hsx : Equiv.swap a b x ≠ b := by
      intro h; apply hx; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h
    by_cases hy : Equiv.swap a b x = y
    · subst hy; simp [Ne.symm hx, hsx]
    · simp [Ne.symm hx, hy, Ne.symm hy]

theorem single_parts (a b : Fin n) (z : GaussianInt) :
    Matrix.single a b z = z.re • Matrix.single a b (1 : GaussianInt) +
      z.im • ((⟨0, 1⟩ : GaussianInt) • Matrix.single a b (1 : GaussianInt)) := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs
  · apply Zsqrtd.ext <;> simp
  · simp

/-- Every map, doubled, is a whole combination of runs. -/
theorem twice_every_map_is_a_whole_combination_of_runs (M : Matrix (Fin n) (Fin n) GaussianInt) :
    (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (ractZ (n := n))) := by
  have hs : ∀ a b : Fin n, (2 : ℤ) • Matrix.single a b (1 : GaussianInt) ∈
      Submodule.span ℤ (Set.range (ractZ (n := n))) := fun a b => by
    rw [twice_a_single_is_a_difference_of_runs]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  have hi : ∀ a b : Fin n, (2 : ℤ) • ((⟨0, 1⟩ : GaussianInt) • Matrix.single a b (1 : GaussianInt)) ∈
      Submodule.span ℤ (Set.range (ractZ (n := n))) := fun a b => by
    rw [i_times_a_single_is_runs, smul_add, smul_sub]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (hs a b)
  rw [Matrix.matrix_eq_sum_single M, Finset.smul_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [single_parts, smul_add, smul_comm (2 : ℤ) (M a b).re, smul_comm (2 : ℤ) (M a b).im]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hs a b)) (Submodule.smul_mem _ _ (hi a b))

theorem toComplex_semiconj : Function.Semiconj GaussianInt.toComplex star star := fun z => by
  simp [GaussianInt.toComplex_star]

/-- A run's map is unitary: its adjoint undoes it. -/
theorem ractZ_unitary (w : List (RMove n)) : (ractZ w)ᴴ * ractZ w = 1 := by
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  rw [Matrix.map_mul, conjTranspose_map _ toComplex_semiconj, ractZ_map, ract_unitary,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-! ### Clause 7 on tallies -/

theorem single_mulVec_Z (u : Fin n → GaussianInt) (i j : Fin n) (c : GaussianInt) :
    Matrix.single j i c *ᵥ u = Pi.single j (c * u i) := by
  funext a
  by_cases h : a = j
  · subst h; simp [mulVec, dotProduct, Matrix.single_apply]
  · simp [mulVec, dotProduct, h, Ne.symm h]

theorem readZ_single (u : Fin n → GaussianInt) (i j : Fin n) (c : GaussianInt) :
    readZ u (Matrix.single j i c) = (c * (star (u j) * u i)).re := by
  rw [readZ, scoreZ, single_mulVec_Z, dotProduct_single, Pi.star_apply]
  ring_nf

/-- States at `u` and at `v` agree on every map exactly when `u` and `v` give one rank-one map. -/
theorem states_agree_on_tallies (u v : Fin n → GaussianInt) (h : ∀ E, readZ u E = readZ v E) :
    ∀ i j, star (u j) * u i = star (v j) * v i := by
  intro i j
  have h1 := h (Matrix.single j i 1)
  have h2 := h (Matrix.single j i ⟨0, -1⟩)
  rw [readZ_single, readZ_single] at h1 h2
  apply Zsqrtd.ext
  · simpa using h1
  · simpa [Zsqrtd.re_mul] using h2

theorem comp_single (i : Fin n) :
    (GaussianInt.toComplex ∘ (Pi.single i (1 : GaussianInt) : Fin n → GaussianInt)) = Pi.single i 1 := by
  funext a
  by_cases h : a = i
  · subst h; simp
  · simp [h]

theorem comp_add (p q : Fin n → GaussianInt) :
    GaussianInt.toComplex ∘ (p + q) = (GaussianInt.toComplex ∘ p) + (GaussianInt.toComplex ∘ q) := by
  funext a; simp

/-- A map that sends each ring's unit and each sum of two rings' units to a multiple of itself is a multiple of
the unit. -/
theorem uniform_scalar_on_units (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (h1 : ∀ i, ∃ c : ℂ, Q *ᵥ Pi.single i 1 = c • Pi.single i 1)
    (h2 : ∀ i j, ∃ c : ℂ, Q *ᵥ (Pi.single i 1 + Pi.single j 1) = c • (Pi.single i 1 + Pi.single j 1)) :
    Q = Q ⟨0, hn⟩ ⟨0, hn⟩ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have col : ∀ i a, a ≠ i → Q a i = 0 := by
    intro i a hai
    obtain ⟨c, hc⟩ := h1 i
    have h := congrFun hc a
    rw [mulVec_single_one'] at h
    simpa [Pi.single_apply, hai] using h
  have diag : ∀ i j, Q i i = Q j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · obtain ⟨c, hc⟩ := h2 i j
      have hi := congrFun hc i
      have hj := congrFun hc j
      simp only [mulVec_add, Pi.add_apply, mulVec_single_one', Pi.smul_apply, smul_eq_mul,
        Pi.single_apply] at hi hj
      rw [col j i hij, if_neg hij] at hi
      rw [col i j (Ne.symm hij), if_neg (Ne.symm hij)] at hj
      simp at hi hj
      rw [hi, hj]
  ext a b
  by_cases h : a = b
  · subst h; simp [diag a ⟨0, hn⟩]
  · simp [col b a h, h]

/-- **Clause 7 on tallies.** Two runs are told apart by completed contexts on Gaussian-integer numbers exactly
when they differ by more than a common phase, a Gaussian unit. -/
theorem two_runs_told_apart_on_tallies (hn : 0 < n) (w w' : List (RMove n)) :
    (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ↔
      ∃ c : GaussianInt, star c * c = 1 ∧ ractZ w = c • ractZ w' := by
  constructor
  · intro h
    have hcomp : ∀ (v : List (RMove n)) (x : Fin n → GaussianInt),
        ract v *ᵥ (GaussianInt.toComplex ∘ x) = GaussianInt.toComplex ∘ (ractZ v *ᵥ x) := by
      intro v x; rw [← ractZ_map]; funext i; rw [Function.comp_apply, RingHom.map_mulVec]
    have hx : ∀ x : Fin n → GaussianInt, ∃ c : ℂ, star c * c = 1 ∧
        GaussianInt.toComplex ∘ (ractZ w *ᵥ x) = c • (GaussianInt.toComplex ∘ (ractZ w' *ᵥ x)) := by
      intro x
      have hg := states_agree_on_tallies _ _ (h x)
      apply proj_eq
      intro i j
      have := congrArg GaussianInt.toComplex (hg i j)
      simpa [map_mul, GaussianInt.toComplex_star] using this
    set Q := (ract w')ᴴ * ract w with hQ
    have hU : ∀ x : Fin n → GaussianInt, ∃ c : ℂ,
        Q *ᵥ (GaussianInt.toComplex ∘ x) = c • (GaussianInt.toComplex ∘ x) := by
      intro x
      obtain ⟨c, -, hc⟩ := hx x
      refine ⟨c, ?_⟩
      rw [hQ, ← mulVec_mulVec, hcomp, hc, ← hcomp, mulVec_smul, mulVec_mulVec, ract_unitary, one_mulVec]
    have hUc := uniform_scalar_on_units hn Q
      (fun i => by obtain ⟨c, hc⟩ := hU (Pi.single i 1); rw [comp_single] at hc; exact ⟨c, hc⟩)
      (fun i j => by
        obtain ⟨c, hc⟩ := hU (Pi.single i 1 + Pi.single j 1)
        rw [comp_add, comp_single, comp_single] at hc; exact ⟨c, hc⟩)
    have hright : ract w' * (ract w')ᴴ = 1 := mul_eq_one_comm.mp (ract_unitary w')
    have hw : ract w = Q ⟨0, hn⟩ ⟨0, hn⟩ • ract w' := by
      calc ract w = ract w' * (ract w')ᴴ * ract w := by rw [hright, Matrix.one_mul]
        _ = ract w' * Q := by rw [hQ, Matrix.mul_assoc]
        _ = Q ⟨0, hn⟩ ⟨0, hn⟩ • ract w' := by
          conv_lhs => rw [hUc]
          rw [Matrix.mul_smul, Matrix.mul_one]
    set QZ := (ractZ w')ᴴ * ractZ w with hQZ
    have hQmap : Q = QZ.map GaussianInt.toComplex := by
      rw [hQ, hQZ, Matrix.map_mul, conjTranspose_map _ toComplex_semiconj, ractZ_map, ractZ_map]
    have hwZ : ractZ w = QZ ⟨0, hn⟩ ⟨0, hn⟩ • ractZ w' := by
      apply Matrix.map_injective GaussianInt.toComplex_injective
      dsimp only
      rw [ractZ_map, hw]
      refine Matrix.ext fun a b => ?_
      rw [hQmap, ← ractZ_map w']
      simp [Matrix.map_apply, Matrix.smul_apply, map_mul]
    refine ⟨QZ ⟨0, hn⟩ ⟨0, hn⟩, ?_, hwZ⟩
    have h1 := congrArg (fun M => (Mᴴ * M) ⟨0, hn⟩ ⟨0, hn⟩) hwZ
    simp only [ractZ_unitary, conjTranspose_smul, smul_mul_smul_comm, ractZ_unitary, Matrix.smul_apply,
      one_apply_eq, smul_eq_mul, mul_one] at h1
    exact h1.symm
  · rintro ⟨c, hc, hw⟩ x E
    have hn1 : c.norm = 1 := by
      have : (c.norm : GaussianInt) = 1 := by rw [Zsqrtd.norm_eq_mul_conj, mul_comm, hc]
      have := congrArg Zsqrtd.re this
      simpa using this
    rw [hw, smul_mulVec, readZ_smul, hn1, one_mul]

/-! ### Clause 9: sizes, and the unit read as one -/

/-- A number's size is the sum of its rings' norms. -/
theorem sizeZ_eq (x : Fin n → GaussianInt) : sizeZ x = ∑ k, (x k).norm := by
  rw [sizeZ, readZ, scoreZ, one_mulVec, dotProduct]
  rw [show (∑ k, (star x) k * x k).re = ∑ k, ((star x) k * x k).re from by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply, mul_comm, ← Zsqrtd.norm_eq_mul_conj]
  simp

/-- A number's size is nought exactly when the number is nought. -/
theorem sizeZ_eq_zero (x : Fin n → GaussianInt) : sizeZ x = 0 ↔ x = 0 := by
  rw [sizeZ_eq, Finset.sum_eq_zero_iff_of_nonneg fun k _ => GaussianInt.norm_nonneg _]
  constructor
  · intro h; funext k; exact GaussianInt.norm_eq_zero.mp (h k (Finset.mem_univ k))
  · rintro rfl k _; simp

/-- The unit reads every number that is not nought as one. -/
theorem the_unit_reads_every_number_as_one (x : Fin n → GaussianInt) (hx : x ≠ 0) : readQ x 1 = 1 := by
  have : (sizeZ x : ℚ) ≠ 0 := by exact_mod_cast mt (sizeZ_eq_zero x).mp hx
  rw [readQ, show readZ x 1 = sizeZ x from rfl, div_self this]

/-! ### Clause 11: states on tallies determine the order -/

theorem readZ_sub (x : Fin n → GaussianInt) (X X' : Matrix (Fin n) (Fin n) GaussianInt) :
    readZ x (X - X') = readZ x X - readZ x X' := scoreZ_sub_map x x X X'

theorem readZ_sum {ι : Type*} (x : Fin n → GaussianInt) (s : Finset ι) (E : ι → Matrix (Fin n) (Fin n) GaussianInt) :
    readZ x (∑ k ∈ s, E k) = ∑ k ∈ s, readZ x (E k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [readZ, scoreZ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [readZ, scoreZ, add_mulVec, dotProduct_add, Zsqrtd.re_add]

/-- The reading at a number, carried into the complex numbers. -/
theorem readZ_cast (x : Fin n → GaussianInt) (A : Matrix (Fin n) (Fin n) GaussianInt) :
    (readZ x A : ℝ) = (star (GaussianInt.toComplex ∘ x) ⬝ᵥ
      (A.map GaussianInt.toComplex *ᵥ (GaussianInt.toComplex ∘ x))).re := by
  rw [readZ, scoreZ, GaussianInt.intCast_re, RingHom.map_dotProduct]
  congr 2
  · funext k; simp [GaussianInt.toComplex_star]
  · funext k; rw [Function.comp_apply, RingHom.map_mulVec]

theorem continuous_form (M : Matrix (Fin n) (Fin n) ℂ) :
    Continuous fun y : Fin n → ℂ => (star y ⬝ᵥ (M *ᵥ y)).re := by
  have e : (fun y : Fin n → ℂ => (star y ⬝ᵥ (M *ᵥ y)).re) = fun y => (∑ i, star (y i) * ∑ j, M i j * y j).re := by
    funext y; simp [dotProduct, mulVec]
  rw [e]
  fun_prop

theorem tendsto_round_div (t : ℝ) :
    Filter.Tendsto (fun m : ℕ => (round ((m : ℝ) * t) : ℝ) / m) Filter.atTop (nhds t) := by
  have h0 : Filter.Tendsto (fun m : ℕ => ((1 / 2 : ℝ)) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.norm_eq_abs, show (round ((m : ℝ) * t) : ℝ) / m - t = -(((m : ℝ) * t - round ((m : ℝ) * t)) / m) by
    field_simp; ring, abs_neg, abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right (abs_sub_round _) hm'.le

/-- Every number is a limit of Gaussian-integer numbers over a whole number. -/
theorem tendsto_rounded (y : Fin n → ℂ) :
    Filter.Tendsto (fun m : ℕ => ((m : ℂ)⁻¹) • (GaussianInt.toComplex ∘
      (fun k => (⟨round ((m : ℝ) * (y k).re), round ((m : ℝ) * (y k).im)⟩ : GaussianInt))))
      Filter.atTop (nhds y) := by
  rw [tendsto_pi_nhds]
  intro k
  have e : (fun m : ℕ => (((m : ℂ)⁻¹) • (GaussianInt.toComplex ∘
      (fun k => (⟨round ((m : ℝ) * (y k).re), round ((m : ℝ) * (y k).im)⟩ : GaussianInt)))) k) =
      fun m : ℕ => (((round ((m : ℝ) * (y k).re) : ℝ) / m : ℝ) : ℂ) +
        (((round ((m : ℝ) * (y k).im) : ℝ) / m : ℝ) : ℂ) * Complex.I := by
    funext m
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, GaussianInt.toComplex_def']
    push_cast
    ring
  rw [e]
  have hre := (Complex.continuous_ofReal.tendsto _).comp (tendsto_round_div (y k).re)
  have him := (Complex.continuous_ofReal.tendsto _).comp (tendsto_round_div (y k).im)
  have := hre.add (him.mul_const Complex.I)
  rw [Complex.re_add_im] at this
  exact this

/-- **Clause 11 on tallies.** A map of Gaussian integers is positive, read in the complex numbers, exactly when
it is self-adjoint and every state at a Gaussian-integer number reads it at least nought. -/
theorem states_on_tallies_determine_the_order (A : Matrix (Fin n) (Fin n) GaussianInt) :
    (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readZ x A := by
  have hH : (A.map GaussianInt.toComplex).IsHermitian ↔ Aᴴ = A := by
    rw [IsHermitian, ← conjTranspose_map _ toComplex_semiconj]
    exact (Matrix.map_injective GaussianInt.toComplex_injective).eq_iff
  rw [posSemidef_iff_dotProduct_mulVec, hH]
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun x => ?_⟩
    have := (Complex.nonneg_iff.mp (h (GaussianInt.toComplex ∘ x))).1
    rw [← readZ_cast] at this
    exact_mod_cast this
  · rintro ⟨hA, h⟩
    have hherm : (A.map GaussianInt.toComplex)ᴴ = A.map GaussianInt.toComplex := by
      rw [← conjTranspose_map _ toComplex_semiconj, hA]
    refine ⟨hA, fun y => Complex.nonneg_iff.mpr ⟨?_, ?_⟩⟩
    · have hlim := ((continuous_form (A.map GaussianInt.toComplex)).tendsto y).comp (tendsto_rounded y)
      refine ge_of_tendsto' hlim fun m => ?_
      set v : Fin n → ℂ := GaussianInt.toComplex ∘
        (fun k => (⟨round ((m : ℝ) * (y k).re), round ((m : ℝ) * (y k).im)⟩ : GaussianInt)) with hv
      set c : ℂ := (m : ℂ)⁻¹ with hc
      have key : star (c • v) ⬝ᵥ (A.map GaussianInt.toComplex *ᵥ (c • v)) =
          (star c * c) * (star v ⬝ᵥ (A.map GaussianInt.toComplex *ᵥ v)) := by
        rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      have hcc : star c * c = (((m : ℝ)⁻¹ * (m : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hc]; simp
      show 0 ≤ (star (c • v) ⬝ᵥ (A.map GaussianInt.toComplex *ᵥ (c • v))).re
      rw [key, hcc, Complex.re_ofReal_mul, hv, ← readZ_cast]
      exact mul_nonneg (mul_self_nonneg _) (by exact_mod_cast h _)
    · rw [the_form_of_a_self_adjoint_matrix_is_real _ hherm y]

/-- **Effect soundness on tallies.** -/
theorem effect_soundness_on_tallies (E : Matrix (Fin n) (Fin n) GaussianInt) (hE : Eᴴ = E)
    (h : ∀ x, 0 ≤ readZ x E ∧ readZ x E ≤ sizeZ x) :
    (E.map GaussianInt.toComplex).PosSemidef ∧ ((1 - E).map GaussianInt.toComplex).PosSemidef := by
  refine ⟨(states_on_tallies_determine_the_order E).mpr ⟨hE, fun x => (h x).1⟩,
    (states_on_tallies_determine_the_order _).mpr ⟨by rw [conjTranspose_sub, hE, conjTranspose_one],
      fun x => ?_⟩⟩
  rw [readZ_sub, show readZ x 1 = sizeZ x from rfl]
  linarith [(h x).2]

/-- **Measurement soundness on tallies.** -/
theorem measurement_soundness_on_tallies {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (E : ι → Matrix (Fin n) (Fin n) GaussianInt) (hE : ∀ k ∈ s, (E k)ᴴ = E k) (hsum : ∑ k ∈ s, E k = 1)
    (hpos : ∀ k ∈ s, ∀ x, 0 ≤ readZ x (E k)) :
    ∀ k ∈ s, ((E k).map GaussianInt.toComplex).PosSemidef ∧
      ((1 - E k).map GaussianInt.toComplex).PosSemidef := by
  intro k hk
  have hrest : 1 - E k = ∑ j ∈ s.erase k, E j := by
    rw [← hsum, ← Finset.add_sum_erase s E hk, add_sub_cancel_left]
  refine ⟨(states_on_tallies_determine_the_order _).mpr ⟨hE k hk, hpos k hk⟩,
    (states_on_tallies_determine_the_order _).mpr ⟨?_, fun x => ?_⟩⟩
  · rw [hrest, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j hj => hE j (Finset.mem_of_mem_erase hj)
  · rw [hrest, readZ_sum]
    exact Finset.sum_nonneg fun j hj => hpos j (Finset.mem_of_mem_erase hj) x

/-! ### The ends, collected -/

/-- **The readout end on tallies.** The two-ended scores on Gaussian-integer numbers separate maps; every map,
doubled, is a whole combination of runs; a run's adjoint is its walk back; and the ratio reading is blind to every
nonzero Gaussian factor. -/
theorem the_K2_readout_end_on_tallies :
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt, (∀ x y, scoreZ x y X = 0) ↔ X = 0) ∧
    (∀ M : Matrix (Fin n) (Fin n) GaussianInt, (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) ∧
    (∀ w : List (RMove n), (ractZ w)ᴴ = ractZ (rwalkBack w)) ∧
    (∀ c : GaussianInt, c ≠ 0 → ∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readQ (c • x) E = readQ x E) :=
  ⟨the_score_null_space_on_tallies_is_nought, twice_every_map_is_a_whole_combination_of_runs,
    the_adjoint_of_a_runs_map_is_its_walk_back,
    fun c hc x E => the_ratio_reading_is_blind_to_a_common_factor c hc x E⟩

/-- **Clause 10 on tallies.** Every map, doubled, is a whole combination of the occupant's runs, and every
reading at a number is a record of phase. -/
theorem clause_10_on_tallies :
    (∀ M : Matrix (Fin n) (Fin n) GaussianInt, (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) ∧
    ∀ (E : Matrix (Fin n) (Fin n) GaussianInt) (t : ℤ),
      APFOccupant.Records.PhaseRecord (fun x : APFOccupant.Records.X n => readZ x E = t) :=
  ⟨twice_every_map_is_a_whole_combination_of_runs, every_reading_on_tallies_is_a_record⟩

/-- **K2's ends on tallies.** -/
theorem the_K2_ends_on_tallies (hn : 0 < n) :
    ((∀ X : Matrix (Fin n) (Fin n) GaussianInt, (∀ x y, scoreZ x y X = 0) ↔ X = 0) ∧
      (∀ M : Matrix (Fin n) (Fin n) GaussianInt, (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) ∧
      (∀ w : List (RMove n), (ractZ w)ᴴ = ractZ (rwalkBack w)) ∧
      (∀ c : GaussianInt, c ≠ 0 → ∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readQ (c • x) E = readQ x E)) ∧
    (∀ w w' : List (RMove n), (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ↔
      ∃ c : GaussianInt, star c * c = 1 ∧ ractZ w = c • ractZ w') ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readZ x E = sizeZ x) → E = 1) ∧
    (∀ x : Fin n → GaussianInt, x ≠ 0 → readQ x 1 = 1) ∧
    (∀ (E : Matrix (Fin n) (Fin n) GaussianInt) (t : ℤ),
      APFOccupant.Records.PhaseRecord (fun x : APFOccupant.Records.X n => readZ x E = t)) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt,
      (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readZ x A) ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, 0 ≤ readZ x E ∧ readZ x E ≤ sizeZ x) →
      (E.map GaussianInt.toComplex).PosSemidef ∧ ((1 - E).map GaussianInt.toComplex).PosSemidef) ∧
    (∀ (s : Finset ℕ) (E : ℕ → Matrix (Fin n) (Fin n) GaussianInt), (∀ k ∈ s, (E k)ᴴ = E k) →
      ∑ k ∈ s, E k = 1 → (∀ k ∈ s, ∀ x, 0 ≤ readZ x (E k)) →
      ∀ k ∈ s, ((E k).map GaussianInt.toComplex).PosSemidef ∧
        ((1 - E k).map GaussianInt.toComplex).PosSemidef) :=
  ⟨the_K2_readout_end_on_tallies, two_runs_told_apart_on_tallies hn, the_certain_effect_on_tallies_is_the_unit,
    the_unit_reads_every_number_as_one, every_reading_on_tallies_is_a_record,
    states_on_tallies_determine_the_order, effect_soundness_on_tallies,
    fun s E hE hsum hpos => measurement_soundness_on_tallies s E hE hsum hpos⟩

end APFSib.K2OnTallies

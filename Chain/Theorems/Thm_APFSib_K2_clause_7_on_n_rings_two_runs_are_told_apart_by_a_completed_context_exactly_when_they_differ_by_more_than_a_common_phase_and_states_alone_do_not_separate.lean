/-
APF Foundation Ledger — theorem node (Sib, K2 readout pass 3, 2026-12-10; not gated, not reviewed)
name: APFSib_K2_clause_7_on_n_rings_two_runs_are_told_apart_by_a_completed_context_exactly_when_they_differ_by_more_than_a_common_phase_and_states_alone_do_not_separate
title: K2's clause 7 on n rings: two runs are told apart by a completed context exactly when they differ by more than a common phase; states alone do not separate the readout algebra
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 20:59 ("Get after it"): clause 7, completed-record context totality,
 against record 153. Paper 5 Supplement v7.33, the remark at lines 932 to 936, read as in this seat's tee-up
 of 3 December (call B (a), not known to be ruled): a difference that matters to a committed record is
 separated by an allowed completed context, and a direction null for every record is null in the quotient.
 Built on the master (ract, rmat, D, P) and K2 readout pass 1 (state, twoEnded, the walk back).
status: PROVED (standard axioms). On the place's number on n held rings, n at least one where stated.
statement: (1) States at two numbers agree on every effect exactly when the numbers give one rank-one
 projector, and then they differ by a unit. (2) A matrix sending every number to a multiple of itself is a
 multiple of the unit. (3) Every run's matrix is unitary. (4) A state is unchanged by a unit on its number.
 (5) Clause 7 (a) on the occupant: two runs are told apart by some completed context, a state at a number
 read through any effect after the run, exactly when one run's matrix is not a unit times the other's. (6)
 Every state reads the quarter turn of the unit as nought, and (7) it is not nought: read on states alone,
 clause 7 (b) fails, and the two-ended scores of pass 1 are what separate.
note: What (5) gives. Record 153 makes a record a proposition that a common phase leaves unchanged, and pass
 16 (on the master) shows two runs one by records exactly when they differ by a power of i on the Gaussian
 numbers. (5) says the same of completed contexts read as states: the records' blindness to a common phase is
 exactly what states at the output see. So, for runs, what the records tell apart and what completed contexts
 tell apart are one. This is the bridge 329 left as a reading, proved for runs; for arbitrary elements of the
 readout algebra it stays a reading. (5) gives a unit, not a power of i; that it is a power of i for runs
 follows from pass 16 and is not restated. What (6) and (7) show: the quarter turn i is invisible to every
 state, so clause 7 (b) holds only with the two-ended scores, which read the run between two numbers. Not
 shown: clauses 9 and 10.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Theorems.Thm_APFSib_K2_readout_on_n_rings_the_adjoint_of_a_runs_matrix_is_its_walk_back_the_two_ended_scores_are_phase_blind_context_and_adjoint_saturated_and_separate_so_the_null_space_is_nought

set_option autoImplicit false

namespace APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix Complex
open scoped ComplexOrder

variable {n : ℕ}

lemma single_mulVec' (y : Fin n → ℂ) (i j : Fin n) (c : ℂ) :
    single j i c *ᵥ y = Pi.single j (c * y i) := by
  ext a
  by_cases h : a = j
  · subst h; simp [mulVec, dotProduct, single_apply]
  · have h' : ¬ j = a := fun e => h e.symm
    simp [mulVec, dotProduct, h']

theorem state_single (y : Fin n → ℂ) (i j : Fin n) (c : ℂ) :
    state y (single j i c) = (c * (star (y j) * y i)).re := by
  simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, single_mulVec', dotProduct_single,
    Pi.star_apply]
  ring_nf

/-- States at `y` and at `z` agree on every effect exactly when `y` and `z` give one rank-one projector. -/
theorem states_agree_iff (y z : Fin n → ℂ) :
    (∀ E, state y E = state z E) ↔ ∀ i j, star (y j) * y i = star (z j) * z i := by
  constructor
  · intro h i j
    have h1 := h (single j i 1)
    have h2 := h (single j i (-I))
    rw [state_single, state_single] at h1 h2
    have e : ∀ a : ℂ, ((-I) * a).re = a.im := fun a => by simp
    rw [e, e] at h2
    rw [one_mul, one_mul] at h1
    exact Complex.ext h1 h2
  · intro h E
    simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, mulVec, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Pi.star_apply, mul_left_comm, h i j, mul_left_comm]

/-- Two numbers with one rank-one projector differ by a unit. -/
theorem proj_eq {y z : Fin n → ℂ} (h : ∀ i j, star (y j) * y i = star (z j) * z i) :
    ∃ c : ℂ, star c * c = 1 ∧ y = c • z := by
  by_cases hz : z = 0
  · refine ⟨1, by simp, ?_⟩
    subst hz
    funext i
    have := h i i
    simp only [Pi.zero_apply, mul_zero] at this
    rw [mul_eq_zero, star_eq_zero, or_self] at this
    simpa using this
  · obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra hc; push Not at hc; exact hz (funext hc)
    have hjj := h j j
    have hzz : star (z j) * z j ≠ 0 := by
      rwa [Ne, mul_eq_zero, star_eq_zero, or_self]
    have hy : y j ≠ 0 := by
      intro hy0; apply hzz; rw [← hjj, hy0, mul_zero]
    have hsy : star (y j) ≠ 0 := by rwa [Ne, star_eq_zero]
    refine ⟨y j / z j, ?_, ?_⟩
    · rw [star_div₀, div_mul_div_comm, hjj, div_self hzz]
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      have hij := h i j
      have hz' : z j ≠ 0 := hj
      field_simp
      apply mul_left_cancel₀ hsy
      calc star (y j) * (y i * z j) = (star (y j) * y i) * z j := by ring
        _ = (star (z j) * z i) * z j := by rw [hij]
        _ = (star (z j) * z j) * z i := by ring
        _ = (star (y j) * y j) * z i := by rw [hjj]
        _ = star (y j) * (y j * z i) := by ring

lemma mulVec_single_one' (Q : Matrix (Fin n) (Fin n) ℂ) (i a : Fin n) :
    (Q *ᵥ Pi.single i 1) a = Q a i := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- A matrix that sends every number to a multiple of itself is a multiple of the unit. -/
theorem uniform_scalar (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ x, ∃ c : ℂ, Q *ᵥ x = c • x) : Q = Q ⟨0, hn⟩ ⟨0, hn⟩ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have col : ∀ i a, a ≠ i → Q a i = 0 := by
    intro i a hai
    obtain ⟨c, hc⟩ := hU (Pi.single i 1)
    have h1 := congrFun hc a
    rw [mulVec_single_one'] at h1
    simpa [Pi.single_apply, hai] using h1
  have diag : ∀ i j, Q i i = Q j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · obtain ⟨c, hc⟩ := hU (Pi.single i 1 + Pi.single j 1)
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

theorem rmat_unitary (m : RMove n) : (rmat m)ᴴ * rmat m = 1 := by
  cases m with
  | knock k =>
    simp only [rmat, D, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext j
    by_cases h : j = k
    · subst h; simp
    · simp [Function.update_of_ne h]
  | exch σ =>
    ext a b
    simp only [rmat, P, mul_apply, conjTranspose_apply, of_apply, one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single (σ.symm a)]
      · simp
      · intro c _ hc
        have : ¬ a = σ c := fun e => hc (by rw [e]; simp)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hab]
      · intro c _
        by_cases h1 : a = σ c
        · have : ¬ b = σ c := fun e => hab (h1.trans e.symm)
          simp [this]
        · simp [h1]

/-- A run's matrix is unitary: its adjoint is its inverse. -/
theorem ract_unitary (w : List (RMove n)) : (ract w)ᴴ * ract w = 1 := by
  induction w with
  | nil => simp [ract]
  | cons m w ih =>
    simp only [ract, conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rmat m)ᴴ, rmat_unitary, Matrix.one_mul, ih]

/-- A state is unchanged by a unit on its number. -/
theorem state_smul_unit (c : ℂ) (hc : star c * c = 1) (y : Fin n → ℂ) : state (c • y) = state y := by
  ext M
  simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, mulVec_smul, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, mul_comm c, hc, one_mul]

/-- **Clause 7 on the occupant.** Two runs are told apart by some completed context (a state at a number,
read through any effect after the run) exactly when they differ by more than a common phase. -/
theorem two_runs_are_told_apart_by_a_completed_context_iff_they_differ_by_more_than_a_common_phase
    (hn : 0 < n) (w w' : List (RMove n)) :
    (∀ x E, state (ract w *ᵥ x) E = state (ract w' *ᵥ x) E) ↔
      ∃ c : ℂ, star c * c = 1 ∧ ract w = c • ract w' := by
  constructor
  · intro h
    have hx : ∀ x, ∃ c : ℂ, star c * c = 1 ∧ ract w *ᵥ x = c • (ract w' *ᵥ x) := fun x =>
      proj_eq ((states_agree_iff _ _).mp (h x))
    set Q := (ract w')ᴴ * ract w with hUdef
    have hU : ∀ x, ∃ c : ℂ, Q *ᵥ x = c • x := by
      intro x
      obtain ⟨c, -, hc⟩ := hx x
      refine ⟨c, ?_⟩
      rw [hUdef, ← mulVec_mulVec, hc, mulVec_smul, mulVec_mulVec, ract_unitary, one_mulVec]
    have hUc := uniform_scalar hn Q hU
    set c := Q ⟨0, hn⟩ ⟨0, hn⟩
    have hright : ract w' * (ract w')ᴴ = 1 := mul_eq_one_comm.mp (ract_unitary w')
    have hw : ract w = c • ract w' := by
      calc ract w = ract w' * (ract w')ᴴ * ract w := by rw [hright, Matrix.one_mul]
        _ = ract w' * Q := by rw [hUdef, Matrix.mul_assoc]
        _ = c • ract w' := by rw [hUc, Matrix.mul_smul, Matrix.mul_one]
    refine ⟨c, ?_, hw⟩
    have h1 := congrArg (fun M => (Mᴴ * M) ⟨0, hn⟩ ⟨0, hn⟩) hw
    simp only [ract_unitary, conjTranspose_smul, smul_mul_smul_comm, ract_unitary, Matrix.smul_apply,
      one_apply_eq, smul_eq_mul, mul_one] at h1
    exact h1.symm
  · rintro ⟨c, hc, hw⟩ x E
    rw [hw, smul_mulVec, state_smul_unit c hc]

/-- **Clause 7 (b), read on states alone, fails.** Every state reads the quarter turn of the unit as nought,
and it is not nought: so a direction null for every state need not be null in the readout algebra. The
two-ended scores (pass 1) are what separate. -/
theorem every_state_reads_the_quarter_turn_of_the_unit_as_nought (y : Fin n → ℂ) :
    state y (I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]
  have h := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg y)).2
  simp [mul_re, ← h]

theorem the_quarter_turn_of_the_unit_is_not_nought (hn : 0 < n) :
    I • (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simp at this

end APFSib.K2Readout

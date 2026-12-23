/-
name: APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
title: A family of at most two N squared runs comes as near as two over N to every turn, and no family of M runs turns a ring by less than the root of two over M
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. every_turn_is_had_as_near_as_two_over_N: for every turn and every N there is a loop of at most 2 N^2 runs, each nothing but common knocks, that turns
    every ring alike by a turn no further from it than 2/N.
 2. no_family_turns_a_ring_by_less: a loop of M runs that keeps a ring to itself and turns it at all turns it by no less than the root of 2/M.
 3. the_rate_along_the_loops: along finer and finer loops the change in the signed count, scaled, comes to the signed count after one knock; and two
    families stand at nought alike with opposite rates.
 4. no_listed_stock_makes_every_turn: whatever processes there are, if they can be listed, some turn is missed.
note: The Auditor (287): the upper bound is said of common turns; the lower one is of the distance of a turn from none. Neither is a bound on the whole bill of every realization. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

theorem slope_steps (s t : ℝ) : ‖slope s - slope t‖ ≤ 2 * |s - t| := by
  have pos : ∀ x : ℝ, (1 : ℝ) ≤ ‖(1 - x * Complex.I : ℂ)‖ := by
    intro x
    have : Complex.normSq (1 - x * Complex.I) = 1 + x ^ 2 := by simp [Complex.normSq_apply]; ring
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (1 - x * Complex.I : ℂ), sq_nonneg x]
  have ne : ∀ x : ℝ, (1 - x * Complex.I : ℂ) ≠ 0 := fun x h => by have := pos x; rw [h] at this; norm_num at this
  have form : ∀ x : ℝ, slope x = (1 + x * Complex.I) / (1 - x * Complex.I) := by
    intro x
    have h : ((1 + x ^ 2 : ℝ) : ℂ) = (1 + x * Complex.I) * (1 - x * Complex.I) := by
      push_cast; linear_combination (x : ℂ) ^ 2 * Complex.I_sq
    have h0 : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)
    rw [slope, div_eq_div_iff h0 (ne x), h]; ring
  have d : slope s - slope t = (2 * Complex.I * ((s - t : ℝ) : ℂ)) / ((1 - s * Complex.I) * (1 - t * Complex.I)) := by
    rw [form, form, div_sub_div _ _ (ne s) (ne t)]; congr 1; push_cast; ring
  rw [d, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (pos s) (pos t))

/-- Any turn is a whole number of quarters and a turn in the first quarter. -/
theorem quarters_and_a_first (u : ℂ) (hu : ‖u‖ = 1) : ∃ (k : ℕ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ u = Complex.I ^ k * slope t := by
  have first : ∀ v : ℂ, ‖v‖ = 1 → 0 ≤ v.re → 0 ≤ v.im → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ v = slope t := by
    intro v hv x0 y0
    have q : v.re ^ 2 + v.im ^ 2 = 1 := by
      have : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv]; norm_num
      rw [Complex.normSq_apply] at this; linarith
    have p : 0 < 1 + v.re := by linarith
    refine ⟨v.im / (1 + v.re), by positivity, ?_, ?_⟩
    · rw [div_le_one p]; nlinarith
    · have den : (1 + (v.im / (1 + v.re)) ^ 2 : ℝ) = 2 / (1 + v.re) := by field_simp; nlinarith
      rw [slope, den, eq_div_iff (by exact_mod_cast (by positivity : (2 / (1 + v.re) : ℝ) ≠ 0))]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pow_two, Complex.add_re, Complex.one_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im]
        field_simp; nlinarith
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pow_two, Complex.add_re, Complex.one_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im]
        field_simp; ring
  have turn : ∀ (k k' : ℕ), Complex.I ^ (k + k') = 1 → (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Complex.I ^ k' * u = slope t) →
      ∃ (k : ℕ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ u = Complex.I ^ k * slope t := by
    rintro k k' h ⟨t, a, b, e⟩
    exact ⟨k, t, a, b, by rw [← e, ← mul_assoc, ← pow_add, h, one_mul]⟩
  have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  rcases le_total 0 u.re with x | x <;> rcases le_total 0 u.im with y | y
  · exact turn 0 0 (by simp) (first _ (by simpa using hu) (by simpa using x) (by simpa using y))
  · exact turn 3 1 I4 (first _ (by simpa using hu) (by simpa using y) (by simpa using x))
  · exact turn 1 3 I4 (first _ (by simpa using hu) (by simpa [pow_succ] using y) (by simpa [pow_succ] using x))
  · exact turn 2 2 I4 (first _ (by simpa using hu) (by simpa [pow_succ] using x) (by simpa [pow_succ] using y))

/-- **1. Fine enough.** For every turn and every `N` there is a loop of at most `2 N²` runs, each nothing but common knocks,
against at most `2 N²`, that turns every ring alike by a turn no further from it than `2 / N`. -/
theorem every_turn_is_had_as_near_as_two_over_N (u : ℂ) (hu : ‖u‖ = 1) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (L : ℕ) (S : List (List (RMove n))) (z : ℂ), LoopNum L S ∧ turnOf L S = z • 1 ∧ ‖z - u‖ ≤ 2 / N ∧
      S.length ≤ 2 * N ^ 2 ∧ L ≤ 2 * N ^ 2 ∧ ∀ w ∈ S, ∃ k : ℕ, ract w = Complex.I ^ k • 1 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have knocks : ∀ k : ℕ, ∃ w : List (RMove n), ract w = Complex.I ^ k • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro k
    obtain ⟨w, hw⟩ := turns_after_an_exchange_are_a_run (fun _ : Fin n => k) 1
    refine ⟨w, ?_⟩
    rw [hw, P_one', Matrix.mul_one]; ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  choose w hw using knocks
  obtain ⟨k, t, t0, t1, rfl⟩ := quarters_and_a_first u hu
  set a : ℕ := ⌊t * N⌋₊ with ha
  have a1 : (a : ℝ) ≤ t * N := Nat.floor_le (by positivity)
  have a2 : t * N < a + 1 := Nat.lt_floor_add_one _
  have aN : a ≤ N := by
    have : (a : ℝ) ≤ N := a1.trans (by nlinarith)
    exact_mod_cast this
  have sq : a ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left aN 2
  let S : List (List (RMove n)) := List.replicate (N ^ 2 - a ^ 2) (w k) ++ List.replicate (2 * a * N) (w (k + 1))
  let L := N ^ 2 + a ^ 2
  have num : runNum S = (Complex.I ^ k * ((N : ℂ) + a * Complex.I) ^ 2) • 1 := by
    simp only [S]
    rw [runNum_append]
    simp only [runNum, List.map_replicate, List.sum_replicate, hw]
    have c : ((N ^ 2 - a ^ 2 : ℕ) : ℂ) = (N : ℂ) ^ 2 - (a : ℂ) ^ 2 := by push_cast [Nat.cast_sub sq]; ring
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, ← add_smul, c]
    congr 1; push_cast; rw [pow_succ]
    linear_combination (-(Complex.I ^ k) * (a : ℂ) ^ 2) * Complex.I_sq
  have size : star (Complex.I ^ k * ((N : ℂ) + a * Complex.I) ^ 2) * (Complex.I ^ k * ((N : ℂ) + a * Complex.I) ^ 2) = ((L : ℝ) * L : ℝ) := by
    have i1 : star (Complex.I ^ k) * Complex.I ^ k = 1 := by rw [star_pow, ← mul_pow]; simp
    have i2 : star ((N : ℂ) + a * Complex.I) * ((N : ℂ) + a * Complex.I) = L := by
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_natCast, L]
      push_cast; linear_combination (-(a : ℂ) ^ 2) * Complex.I_sq
    rw [star_mul', star_pow (R := ℂ) ((N : ℂ) + a * Complex.I) 2]
    calc _ = (star (Complex.I ^ k) * Complex.I ^ k) * (star ((N : ℂ) + a * Complex.I) * ((N : ℂ) + a * Complex.I)) ^ 2 := by ring
      _ = _ := by rw [i1, i2]; push_cast; ring
  have Lpos : 1 ≤ L := by simp only [L]; have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN; omega
  have L0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  refine ⟨L, S, Complex.I ^ k * slope ((a : ℝ) / N), ⟨Lpos, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [num, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, size]
    ext i j; simp [Matrix.smul_apply]
  · rw [turnOf, num]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc]
    congr 1
    have N1 : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
    have L1 : ((N : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
      have : ((L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast L0
      simpa [L] using this
    have L2 : (1 + ((a : ℂ) / N) ^ 2) ≠ 0 := by
      intro z; apply L1; field_simp at z; linear_combination z
    simp only [slope, L]; push_cast
    field_simp
  · rw [← mul_sub, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    refine (slope_steps _ _).trans ?_
    have : |(a : ℝ) / N - t| ≤ 1 / N := by
      rw [abs_le]; constructor
      · rw [neg_le_sub_iff_le_add, ← add_div, le_div_iff₀ N0]; linarith
      · have : (a : ℝ) / N ≤ t := by rw [div_le_iff₀ N0]; exact a1
        have : (0 : ℝ) ≤ 1 / N := by positivity
        linarith
    calc 2 * |(a : ℝ) / N - t| ≤ 2 * (1 / N) := by linarith
      _ = 2 / N := by ring
  · simp only [S, List.length_append, List.length_replicate]
    zify [sq]; nlinarith [sq_nonneg ((N : ℤ) - a)]
  · simp only [L]; omega
  · intro v hv
    simp only [S, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨k, hw k⟩
    · exact ⟨k + 1, hw (k + 1)⟩

/-- **2. And no finer.** A loop that keeps ring `r` to itself and turns it at all is against no more than its own number of
runs, and turns it by no less than the root of two over that number. -/
theorem no_family_turns_a_ring_by_less (r : Fin n) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) (z : ℂ)
    (e : turnOf L S *ᵥ Pi.single r 1 = z • Pi.single r 1) :
    L ≤ S.length ∧ (z ≠ 1 → 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 ∧ 2 / (S.length : ℝ) ≤ ‖z - 1‖ ^ 2) := by
  have z1 := a_sector_turn_has_size_one r z ⟨L, S, h, e⟩
  have Lr : (0 : ℝ) < L := by exact_mod_cast h.1
  have ent : runNum S r r = (L : ℂ) * z := by
    have k := congrFun e r
    have : (turnOf L S *ᵥ Pi.single r 1) r = ((L : ℝ)⁻¹ : ℝ) • runNum S r r := by rw [turnOf, mulVec_single_one]; rfl
    rw [this] at k
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Complex.real_smul] at k
    have Lc : (L : ℂ) ≠ 0 := by exact_mod_cast Lr.ne'
    rw [← k]; push_cast; rw [← mul_assoc, mul_inv_cancel₀ Lc, one_mul]
  have one : ∀ w : List (RMove n), ‖ract w r r‖ ≤ 1 := by
    intro w
    have u := congrFun (congrFun (ract_unitary w) r) r
    rw [Matrix.mul_apply, one_apply_eq] at u
    have u2 : ∑ i, ‖ract w i r‖ ^ 2 = 1 := by
      have : ((∑ i, ‖ract w i r‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← u]; push_cast; refine Finset.sum_congr rfl fun i _ => ?_
        rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
      exact_mod_cast this
    have := Finset.single_le_sum (f := fun i => ‖ract w i r‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ r)
    rw [u2] at this
    nlinarith [norm_nonneg (ract w r r)]
  have few : ∀ S : List (List (RMove n)), ‖runNum S r r‖ ≤ S.length := by
    intro S
    induction S with
    | nil => simp [runNum]
    | cons w S ih =>
        rw [show runNum (w :: S) = ract w + runNum S from rfl, Matrix.add_apply, List.length_cons]
        refine (norm_add_le _ _).trans ?_
        push_cast; linarith [one w]
  have a : (L : ℝ) ≤ S.length := by
    have := few S
    rwa [ent, norm_mul, z1, mul_one, Complex.norm_natCast] at this
  refine ⟨by exact_mod_cast a, fun hz => ?_⟩
  obtain ⟨M, hM⟩ := a_familys_number_is_gaussian S
  have g : (L : ℝ) * z.re = ((M r r).re : ℝ) := by
    have := congrArg Complex.re ent
    rw [hM, Matrix.map_apply] at this
    rw [GaussianInt.intCast_re, this]; simp
  have nz : z.re ^ 2 + z.im ^ 2 = 1 := by
    have : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, z1]; norm_num
    rw [Complex.normSq_apply] at this; linarith
  have lt : z.re < 1 := by
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg z.im]) fun q => hz ?_
    have : z.im = 0 := by rw [q] at nz; nlinarith
    exact Complex.ext (by simp [q]) (by simp [this])
  have gap : (1 : ℝ) ≤ L - L * z.re := by
    have : ((M r r).re : ℝ) < (L : ℝ) := by rw [← g]; nlinarith
    have : (M r r).re < (L : ℤ) := by exact_mod_cast this
    have : (M r r).re + 1 ≤ (L : ℤ) := this
    have : ((M r r).re : ℝ) + 1 ≤ L := by exact_mod_cast this
    rw [g]; linarith
  have dist : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; linarith
  have b : 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 := by
    rw [dist, div_le_iff₀ Lr]; nlinarith
  exact ⟨b, (div_le_div_of_nonneg_left (by norm_num) Lr a).trans b⟩

/-- **3. The rate of change of the signed count along the loops themselves is the count after a knock.** The loops that turn
by `(m + i)² / (m² + 1)` get as small as wanted; the change they make in the signed count, times `m / 2`, comes to the
signed count after one knock. And two families stand at nought alike with opposite rates: the paper's two germs. -/
theorem the_rate_along_the_loops (r : Fin n) :
    (∀ m : ℕ, CommonTurn n (((m : ℂ) + Complex.I) ^ 2 / ((m : ℂ) ^ 2 + 1))) ∧
      (∀ P : List (Outs n), Filter.Tendsto (fun m : ℕ => (m / 2 : ℝ) *
        (shown (((m : ℂ) + Complex.I) ^ 2 / ((m : ℂ) ^ 2 + 1) * famNum P r) - signedCount r P)) Filter.atTop
          (nhds (signedCount r (P.map cknock)))) ∧
      ∃ P Q : List (Outs n), signedCount r P = 0 ∧ signedCount r Q = 0 ∧ signedCount r (P.map cknock) = -2 ∧
        signedCount r (Q.map cknock) = 2 := by
  refine ⟨fun m => ?_, fun P => ?_, [fun _ => false, fun x => !x.2], [fun _ => true, fun x => x.2], ?_, ?_, ?_, ?_⟩
  · have w0 : (⟨m, 1⟩ : GaussianInt) ≠ 0 := by intro h; have := congrArg Zsqrtd.im h; simp at this
    have := squares_are_common_turns (n := n) ⟨m, 1⟩ w0
    convert this using 2
    · simp [GaussianInt.toComplex_def']
    · simp [Zsqrtd.norm]; ring
  · set x := famNum P r
    rw [((the_first_jet_of_a_ring r).1 P).1, signed_count_is_shown]
    have step : ∀ m : ℕ, ((m : ℂ) / 2) * (((m : ℂ) + Complex.I) ^ 2 / ((m : ℂ) ^ 2 + 1) - 1) = Complex.I - ((m : ℂ) - Complex.I)⁻¹ := by
      intro m
      have f : (m : ℂ) ^ 2 + 1 = (m + Complex.I) * (m - Complex.I) := by linear_combination (1 : ℂ) * Complex.I_sq
      have h1 : (m : ℂ) + Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
      have h2 : (m : ℂ) - Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
      rw [f]; field_simp
      linear_combination (2 : ℂ) * Complex.I_sq
    have small : Filter.Tendsto (fun m : ℕ => ((m : ℂ) - Complex.I)⁻¹) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have m0 : (0 : ℝ) < m := by exact_mod_cast hm
      rw [norm_inv]
      refine inv_anti₀ m0 ?_
      have := Complex.abs_re_le_norm ((m : ℂ) - Complex.I)
      simpa [abs_of_pos m0] using this
    have main : Filter.Tendsto (fun m : ℕ => (Complex.I - ((m : ℂ) - Complex.I)⁻¹) * x) Filter.atTop (nhds (Complex.I * x)) := by
      have := (tendsto_const_nhds (x := Complex.I)).sub small
      rw [sub_zero] at this
      exact this.mul_const x
    have sc : Continuous shown := by unfold shown; fun_prop
    refine ((sc.tendsto _).comp main).congr fun m => ?_
    simp only [Function.comp]
    rw [← step m]
    simp only [shown]
    set c := ((m : ℂ) + Complex.I) ^ 2 / ((m : ℂ) ^ 2 + 1)
    have : (m : ℂ) / 2 * (c - 1) * x = ((m / 2 : ℝ) : ℂ) * (c * x - x) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]; ring
  all_goals simp [signedCount, signOf, cknock]
  all_goals norm_num

/-- **4. No stock of processes that can be listed has the whole circle for its turns, taken one by one.** Whatever they are and
whatever turn each makes, some turn is missed. The loops of held rings can be listed, and so can the finite words of any
finite or listed stock of moves. So a circle of exact turns is not a thing that a finite context could have and this one lacks. -/
theorem no_listed_stock_makes_every_turn {Q : Type*} [Countable Q] (f : Q → ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ q, f q ≠ u := by
  have d : Dense (⋂ q, ({(f q).re}ᶜ : Set ℝ)) :=
    dense_iInter_of_isOpen (fun q => isOpen_compl_singleton) fun q => dense_compl_singleton _
  obtain ⟨x, hx, h0, h1⟩ := d.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.2 (zero_lt_one' ℝ))
  have pos : (0 : ℝ) ≤ 1 - x ^ 2 := by nlinarith
  refine ⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, ?_, fun q hq => Set.mem_iInter.1 hx q (by simp [hq])⟩
  have q : Complex.normSq ⟨x, Real.sqrt (1 - x ^ 2)⟩ = 1 := by
    rw [Complex.normSq_mk, Real.mul_self_sqrt pos]; ring
  rw [Complex.normSq_eq_norm_sq] at q
  nlinarith [norm_nonneg (⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ)]

theorem the_loops_can_be_listed : Countable (List (List (RMove n))) := inferInstance

end APFSib.K3OnTheOccupant

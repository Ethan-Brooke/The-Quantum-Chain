/-
name: APFSib_the_loops_are_a_group_told_apart_by_completed_scores_and_the_common_turns_they_make_come_as_near_as_wanted_to_the_whole_circle_which_single_runs_do_not
title: The loops are a group told apart by completed scores, and the common turns they make come as near as wanted to the whole circle, which single runs do not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_loop_keeps_the_ledger_form, the_ledger_form_is_positive: walking back is the ledger adjoint and the inverse, loops keep the form, and the form
    is positive.
 2. loops_turn_alike_exactly_when_no_score_tells: two loops act alike exactly when no completed score tells them apart, each taken as many times as
    the other's reference. any_two_loops_differ_by_one.
 3. the_loops_turns_are_the_gaussian_unitaries: what loops do is exactly the size-keeping matrices with entries in the Gaussian fractions.
 4. three_and_four_against_five, the_gate_never_comes_back: three runs that do nothing with four common knocks turn every ring by (3+4i)/5, and no
    power of that turn is doing nothing.
 5. the_common_turns_close_to_the_circle, common_turns_are_joined_by_steps_as_small_as_wanted: the common turns close to the circle, which is joined.
 6. without_merging_there_are_only_four: a single run that turns every ring alike turns it by whole quarters.
note: The second of two parts of Sib's LoopsAndTheCircle. The circle is the closure of the turns that loops make, read "to any fineness, in a large enough region" by the author's ruling of 26 November on K3's continuous clauses. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Theorems.Thm_APFSib_a_loop_is_a_family_that_its_walk_back_undoes_to_every_completed_score_and_loops_done_one_after_another_or_walked_back_are_loops
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **2. A loop keeps the ledger form, and its walk back is its adjoint and its inverse.** -/
theorem a_loop_keeps_the_ledger_form (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) :
    turnOf L (back S) = (turnOf L S)ᴴ ∧ turnOf L (back S) * turnOf L S = 1 ∧ turnOf L S * turnOf L (back S) = 1 ∧
      (∀ x y, twoEnded (turnOf L S *ᵥ x) (turnOf L S *ᵥ y) 1 = twoEnded x y 1) ∧
      ∀ x y, twoEnded (turnOf L S *ᵥ x) y 1 = twoEnded x (turnOf L (back S) *ᵥ y) 1 := by
  have a : turnOf L (back S) = (turnOf L S)ᴴ := by
    rw [turnOf, turnOf, back, runNum_back, conjTranspose_smul, star_trivial]
  have u := turnOf_unitary L S h
  refine ⟨a, by rw [a, u], by rw [a]; exact mul_eq_one_comm.1 u, fun x y => ?_, fun x y => ?_⟩
  · simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec]
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, u, vecMul_one]
  · simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec]
    rw [star_mulVec, dotProduct_mulVec, a]
    try rw [conjTranspose_conjTranspose]

open scoped ComplexOrder in
/-- The ledger form is positive: nothing but nothing has size nought. -/
theorem the_ledger_form_is_positive (x : Fin n → ℂ) (hx : x ≠ 0) : 0 < twoEnded x x 1 := by
  have h : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have := (Complex.lt_def.1 h).1
  simpa [twoEnded] using this

theorem copies_num (k : ℕ) (S : List (List (RMove n))) : runNum (copies k S) = (k : ℝ) • runNum S := by
  induction k with
  | zero => simp [copies, runNum]
  | succ k ih =>
      rw [copies, List.replicate_succ, List.flatten_cons, runNum_append, ← copies, ih]; push_cast; module

/-- **3. Two loops turn alike exactly when no completed score tells them apart,** each taken as many times as the other's
reference. So distinct turns are told apart, and the group acts faithfully. -/
theorem loops_turn_alike_exactly_when_no_score_tells (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n))
    (hT : ∀ o, Tests (T o) o) (L L' : ℕ) (S S' : List (List (RMove n))) (hL : 1 ≤ L) (hL' : 1 ≤ L') :
    turnOf L S = turnOf L' S' ↔ StrongEq eps T (copies L' S) (copies L S') := by
  have a : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have a' : (L' : ℝ) ≠ 0 := by exact_mod_cast (show L' ≠ 0 by omega)
  rw [(strongly_equivalent_exactly_when_scored_alike eps heps T hT _ _).2, copies_num, copies_num, turnOf, turnOf]
  constructor
  · intro h
    have := congrArg (((L : ℝ) * L') • ·) h
    simp only [smul_smul] at this
    rwa [show (L : ℝ) * L' * (L : ℝ)⁻¹ = L' by field_simp, show (L : ℝ) * L' * (L' : ℝ)⁻¹ = L by field_simp] at this
  · intro h
    have := congrArg (((L : ℝ) * L')⁻¹ • ·) h
    simp only [smul_smul] at this
    rwa [show ((L : ℝ) * L')⁻¹ * L' = (L : ℝ)⁻¹ by field_simp, show ((L : ℝ) * L')⁻¹ * L = (L' : ℝ)⁻¹ by field_simp] at this

/-- **Any unitary matrix of whole Gaussian numbers over a whole number is what some loop does.** -/
theorem a_gaussian_unitary_is_a_loops_turn (M : Matrix (Fin n) (Fin n) GaussianInt) (L : ℕ) (hL : 1 ≤ L)
    (h : (M.map GaussianInt.toComplex)ᴴ * M.map GaussianInt.toComplex = ((L : ℝ) * L) • 1) :
    ∃ S, LoopNum (2 * L) S ∧ turnOf (2 * L) S = ((L : ℝ)⁻¹) • M.map GaussianInt.toComplex := by
  obtain ⟨S, hS⟩ := every_doubled_map_is_a_familys (n := n) M
  have l0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have e : runNum S = (2 : ℝ) • M.map GaussianInt.toComplex := by
    rw [hS]; ext i j; simp [Matrix.smul_apply]
  refine ⟨S, ⟨by omega, ?_⟩, ?_⟩
  · rw [e, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]; push_cast; congr 1; ring
  · rw [turnOf, e, smul_smul]; push_cast; congr 1; field_simp

/-- A family's number is a matrix of whole Gaussian numbers. -/
theorem a_familys_number_is_gaussian (S : List (List (RMove n))) :
    ∃ M : Matrix (Fin n) (Fin n) GaussianInt, runNum S = M.map GaussianInt.toComplex := by
  induction S with
  | nil => exact ⟨0, by ext i j; simp [runNum]⟩
  | cons w S ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨ractZ w + M, ?_⟩
      rw [show runNum (w :: S) = ract w + runNum S by simp [runNum], hM, ← ractZ_map]; ext i j; simp

/-- **So the loops' turns are exactly the unitary matrices with entries in the Gaussian fractions.** -/
theorem the_loops_turns_are_the_gaussian_unitaries (Un : Matrix (Fin n) (Fin n) ℂ) :
    (∃ L S, LoopNum L S ∧ turnOf L S = Un) ↔
      Unᴴ * Un = 1 ∧ ∃ (L : ℕ) (M : Matrix (Fin n) (Fin n) GaussianInt), 1 ≤ L ∧ Un = ((L : ℝ)⁻¹) • M.map GaussianInt.toComplex := by
  constructor
  · rintro ⟨L, S, h, rfl⟩
    obtain ⟨M, hM⟩ := a_familys_number_is_gaussian S
    exact ⟨turnOf_unitary L S h, L, M, h.1, by rw [turnOf, hM]⟩
  · rintro ⟨u, L, M, hL, rfl⟩
    have l0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    obtain ⟨S, h, e⟩ := a_gaussian_unitary_is_a_loops_turn M L hL (by
      rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at u
      have := congrArg (((L : ℝ) * L) • ·) u
      simp only [smul_smul] at this
      rwa [show (L : ℝ) * L * ((L : ℝ)⁻¹ * (L : ℝ)⁻¹) = 1 by field_simp, one_smul] at this)
    exact ⟨_, S, h, e⟩

/-- **Any two loops differ by one loop, and one only.** -/
theorem any_two_loops_differ_by_one (A B : loopGroup n) : ∃! D : loopGroup n, D * A = B :=
  ⟨B * A⁻¹, by simp, fun D h => by rw [← h]; simp⟩

/-- **4. The square of any Gaussian whole number, over its size, is a common turn.** -/
theorem squares_are_common_turns (w : GaussianInt) (hw : w ≠ 0) :
    CommonTurn n (w.toComplex ^ 2 / (w.norm : ℂ)) := by
  have pos : 0 < w.norm := GaussianInt.norm_pos.2 hw
  obtain ⟨S, hS⟩ := every_doubled_map_is_a_familys (n := n) ((w ^ 2) • (1 : Matrix (Fin n) (Fin n) GaussianInt))
  have num : runNum S = (2 * w.toComplex ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hS]; ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_pow, Matrix.one_apply]
    split_ifs <;> simp
  have size : star (w.toComplex) * w.toComplex = (w.norm : ℂ) := by
    rw [show star w.toComplex = (star w).toComplex from (GaussianInt.toComplex_star w).symm, ← map_mul, mul_comm,
      ← Zsqrtd.norm_eq_mul_conj]; simp
  have cast : ((w.norm.toNat : ℕ) : ℝ) = (w.norm : ℝ) := by
    have : ((w.norm.toNat : ℕ) : ℤ) = w.norm := Int.toNat_of_nonneg pos.le
    exact_mod_cast this
  refine ⟨2 * w.norm.toNat, S, ⟨by omega, ?_⟩, ?_⟩
  · rw [num, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]
    split_ifs
    · push_cast [cast]
      rw [← size]
      simp only [star_mul', star_pow, star_ofNat]; ring
    · simp
  · have n0 : (w.norm : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    rw [turnOf, num]
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]
    split_ifs
    · push_cast
      rw [show ((w.norm.toNat : ℕ) : ℂ) = (w.norm : ℂ) by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) cast]
      field_simp
    · simp

/-- **5. Three runs that do nothing beside four common knocks, against five:** a turn of 3/5 and 4/5, less than a quarter. -/
theorem three_and_four_against_five : ∃ j : List (RMove n), ract j = Complex.I • 1 ∧
    LoopNum 5 (List.replicate 3 [] ++ List.replicate 4 j) ∧
    turnOf 5 (List.replicate 3 [] ++ List.replicate 4 j) = ((3 + 4 * Complex.I) / 5) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨j, hj⟩ := turns_after_an_exchange_are_a_run (fun _ : Fin n => 1) 1
  have h : ract j = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hj, P_one', Matrix.mul_one]; ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have num : runNum (List.replicate 3 ([] : List (RMove n)) ++ List.replicate 4 j) = (3 + 4 * Complex.I) • 1 := by
    rw [runNum_append]
    simp only [runNum, List.map_replicate, List.sum_replicate, h, show ract ([] : List (RMove n)) = 1 from rfl]
    module
  refine ⟨j, h, ⟨by norm_num, ?_⟩, ?_⟩
  · rw [num, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]
    split_ifs
    · apply Complex.ext <;> simp <;> norm_num
    · simp
  · rw [turnOf, num]
    ext a b
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]
    split_ifs
    · push_cast; ring
    · simp

/-- **6. That turn never comes back:** no power of it is doing nothing. It is Paper 5's gate of infinite order. -/
theorem the_gate_never_comes_back (k : ℕ) (hk : 1 ≤ k) : ((3 + 4 * Complex.I) / 5 : ℂ) ^ k ≠ 1 := by
  intro h
  have g : GaussianInt.toComplex ((⟨3, 4⟩ : GaussianInt) ^ k) = GaussianInt.toComplex ((5 : GaussianInt) ^ k) := by
    rw [map_pow, map_pow, map_ofNat, show GaussianInt.toComplex ⟨3, 4⟩ = 3 + 4 * Complex.I by simp [GaussianInt.toComplex_def']]
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (by norm_num))] at h
    exact h
  have h2 := congrArg (Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩) (GaussianInt.toComplex_injective g)
  simp only [map_pow, map_ofNat, Zsqrtd.lift_apply_apply] at h2
  rw [show (((3 : ℤ) : ZMod 5) + ((4 : ℤ) : ZMod 5) * 2) = 1 by decide, show (OfNat.ofNat 5 : ZMod 5) = 0 by decide, one_pow,
    zero_pow (by omega)] at h2
  exact absurd h2 (by decide)

theorem a_common_turn_has_size_one (hn : 1 ≤ n) (z : ℂ) (h : CommonTurn n z) : ‖z‖ = 1 := by
  obtain ⟨L, S, hS, e⟩ := h
  have u := turnOf_unitary L S hS
  rw [e, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul] at u
  have := congrFun (congrFun u ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
  have q : ((Complex.normSq z : ℝ) : ℂ) = 1 := by rw [← this, Complex.normSq_eq_conj_mul_self]; rfl
  have q' : Complex.normSq z = 1 := by exact_mod_cast q
  rw [Complex.normSq_eq_norm_sq] at q'
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

/-- The squares of Gaussian whole numbers, over their sizes, come as near as wanted to every number of size one. -/
theorem squares_come_near_every_turn (u : ℂ) (hu : ‖u‖ = 1) (d : ℝ) (hd : 0 < d) :
    ∃ w : GaussianInt, w ≠ 0 ∧ ‖w.toComplex ^ 2 / (w.norm : ℂ) - u‖ < d := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Complex.exp (t * Complex.I) = u := by
    refine ⟨Complex.arg u, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I u
    rwa [hu, Complex.ofReal_one, one_mul] at this
  set v : ℂ := Complex.exp ((t / 2 : ℝ) * Complex.I) with hv
  have v0 : v ≠ 0 := Complex.exp_ne_zero _
  have vv : v ^ 2 = Complex.exp (t * Complex.I) := by rw [hv, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have vn : (Complex.normSq v : ℝ) = 1 := by rw [Complex.normSq_eq_norm_sq, hv, Complex.norm_exp_ofReal_mul_I]; norm_num
  let g : ℕ → GaussianInt := fun m => ⟨round ((m : ℝ) * v.re), round ((m : ℝ) * v.im)⟩
  have lim : Filter.Tendsto (fun m : ℕ => ((m : ℂ)⁻¹) * (g m).toComplex) Filter.atTop (nhds v) := by
    have := (tendsto_pi_nhds.1 (tendsto_rounded (fun _ : Fin 1 => v))) 0
    simpa using this
  have cont : ContinuousAt (fun z : ℂ => z ^ 2 / (Complex.normSq z : ℂ)) v := by
    refine ContinuousAt.div (by fun_prop) (Complex.continuous_ofReal.continuousAt.comp Complex.continuous_normSq.continuousAt) ?_
    rw [vn]; norm_num
  have lim2 := cont.tendsto.comp lim
  simp only [vn, vv, Complex.ofReal_one, div_one] at lim2
  have ev := (Metric.tendsto_nhds.1 lim2 d hd).and ((Metric.tendsto_nhds.1 lim ‖v‖ (norm_pos_iff.2 v0)).and (Filter.eventually_gt_atTop 0))
  obtain ⟨m, h1, h2, h3⟩ := ev.exists
  have m0 : (m : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have g0 : g m ≠ 0 := by
    intro h
    rw [h] at h2
    simp at h2
  refine ⟨g m, g0, ?_⟩
  have nz : (Complex.normSq (g m).toComplex : ℂ) = ((g m).norm : ℂ) := by
    rw [← GaussianInt.intCast_real_norm]; push_cast; rfl
  have same : ((g m).toComplex ^ 2 / ((g m).norm : ℂ)) =
      (((m : ℂ)⁻¹) * (g m).toComplex) ^ 2 / (Complex.normSq (((m : ℂ)⁻¹) * (g m).toComplex) : ℂ) := by
    have n0 : ((g m).norm : ℂ) ≠ 0 := by exact_mod_cast (GaussianInt.norm_pos.2 g0).ne'
    rw [Complex.normSq_mul, ← nz] at *
    simp only [map_inv₀, Complex.normSq_natCast]
    push_cast
    field_simp
  rw [same, ← dist_eq_norm]
  exact h1

/-- **7. The common turns come as near as wanted to every turn.** -/
theorem common_turns_come_near_every_turn (u : ℂ) (hu : ‖u‖ = 1) (d : ℝ) (hd : 0 < d) : ∃ z, CommonTurn n z ∧ ‖z - u‖ < d := by
  obtain ⟨w, w0, h⟩ := squares_come_near_every_turn u hu d hd
  exact ⟨_, squares_are_common_turns w w0, h⟩

/-- **8. The closure is the whole circle, and it is connected.** -/
theorem the_common_turns_close_to_the_circle (hn : 1 ≤ n) :
    closure {z | CommonTurn n z} = Metric.sphere (0 : ℂ) 1 ∧ IsConnected (closure {z | CommonTurn n z}) ∧
      IsPathConnected (closure {z | CommonTurn n z}) := by
  have e : closure {z | CommonTurn n z} = Metric.sphere (0 : ℂ) 1 := by
    apply Set.Subset.antisymm
    · refine closure_minimal (fun z hz => ?_) Metric.isClosed_sphere
      rw [mem_sphere_zero_iff_norm]; exact a_common_turn_has_size_one hn z hz
    · intro u hu
      rw [mem_sphere_zero_iff_norm] at hu
      rw [Metric.mem_closure_iff]
      intro d hd
      obtain ⟨z, hz, h⟩ := common_turns_come_near_every_turn (n := n) u hu d hd
      exact ⟨z, hz, by rw [dist_comm, dist_eq_norm]; exact h⟩
  have r : Metric.sphere (0 : ℂ) 1 = Set.range fun t : ℝ => Complex.exp (t * Complex.I) := by
    ext u
    rw [mem_sphere_zero_iff_norm]
    constructor
    · intro hu
      refine ⟨Complex.arg u, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu, Complex.ofReal_one, one_mul] at this
    · rintro ⟨t, rfl⟩; exact Complex.norm_exp_ofReal_mul_I t
  have p : IsPathConnected (Metric.sphere (0 : ℂ) 1) := by
    rw [r]; exact isPathConnected_range (by fun_prop)
  rw [e]
  exact ⟨rfl, p.isConnected, p⟩

/-- **9. Connected to any fineness.** From doing nothing to any common turn there is a chain of common turns, each step
smaller than whatever is asked. -/
theorem common_turns_are_joined_by_steps_as_small_as_wanted (hn : 1 ≤ n) (z : ℂ) (hz : CommonTurn n z) (d : ℝ) (hd : 0 < d) :
    ∃ (N : ℕ) (c : ℕ → ℂ), c 0 = 1 ∧ c N = z ∧ (∀ j, CommonTurn n (c j)) ∧ ∀ j, j < N → ‖c (j + 1) - c j‖ < d := by
  have h1 : CommonTurn n 1 := ⟨1, [[]], loop_nothing, by simp [turnOf, runNum, ract]⟩
  have zn := a_common_turn_has_size_one hn z hz
  set t := Complex.arg z
  have zt : Complex.exp (t * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z; rwa [zn, Complex.ofReal_one, one_mul] at this
  obtain ⟨M, hM⟩ := exists_nat_gt (|t| / (d / 3))
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  let e : ℕ → ℂ := fun j => Complex.exp (((t * j / M : ℝ)) * Complex.I)
  have en : ∀ j, ‖e j‖ = 1 := fun j => Complex.norm_exp_ofReal_mul_I _
  choose a ha hb using fun j => common_turns_come_near_every_turn (n := n) (e j) (en j) (d / 3) (by positivity)
  let c : ℕ → ℂ := fun j => if j = 0 then 1 else if j = M then z else a j
  have near : ∀ j, ‖c j - e j‖ < d / 3 := by
    intro j
    by_cases h0 : j = 0
    · subst h0; simp [c, e]; positivity
    · by_cases hj : j = M
      · subst hj
        have : e j = z := by simp only [e]; rw [mul_div_assoc, div_self M0.ne', mul_one, zt]
        simp only [c, h0, if_false, if_true, this, sub_self, norm_zero]; positivity
      · simp only [c, h0, hj, if_false]; exact hb j
  have step : ∀ j, ‖e (j + 1) - e j‖ ≤ |t| / M := by
    intro j
    have : e (j + 1) - e j = e j * (Complex.exp (((t / M : ℝ)) * Complex.I) - 1) := by
      simp only [e]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [this, norm_mul, en, one_mul]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t / M)
    rw [mul_comm Complex.I] at this
    refine this.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos M0]
  refine ⟨M, c, by simp [c], ?_, fun j => ?_, fun j _ => ?_⟩
  · have : M ≠ 0 := by rintro rfl; simp at M0
    simp [c, this]
  · simp only [c]; split_ifs
    · exact h1
    · exact hz
    · exact ha j
  · have s := step j
    have small : |t| / M < d / 3 := by
      rw [div_lt_iff₀ M0]; rw [div_lt_iff₀ (by positivity)] at hM; linarith
    calc ‖c (j + 1) - c j‖ = ‖(c (j + 1) - e (j + 1)) + (e (j + 1) - e j) + (e j - c j)‖ := by congr 1; ring
      _ ≤ ‖c (j + 1) - e (j + 1)‖ + ‖e (j + 1) - e j‖ + ‖e j - c j‖ := norm_add₃_le
      _ < d / 3 + d / 3 + d / 3 := by
          have := near (j + 1); have := near j; rw [norm_sub_rev (e j)]; linarith
      _ = d := by ring

/-- **10. Without merging there are only four.** A single run that turns every ring's number by one amount turns it by a
whole number of quarter turns. So the smooth turn is merging's. -/
theorem without_merging_there_are_only_four (hn : 1 ≤ n) (w : List (RMove n)) (z : ℂ) (h : ract w = z • 1) : z ^ 4 = 1 := by
  have e : z = (ractZ w ⟨0, hn⟩ ⟨0, hn⟩).toComplex := by
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    rw [← ractZ_map] at this
    simpa using this.symm
  set g := ractZ w ⟨0, hn⟩ ⟨0, hn⟩
  have u := ract_unitary w
  rw [h, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul] at u
  have q := congrFun (congrFun u ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at q
  have gu : star g * g = 1 := by
    apply GaussianInt.toComplex_injective
    rw [map_mul, GaussianInt.toComplex_star, map_one, ← e]; exact q
  have nn : g.norm = 1 := by
    have : (g.norm : GaussianInt) = 1 := by rw [Zsqrtd.norm_eq_mul_conj, mul_comm, gu]
    have := congrArg Zsqrtd.re this
    simpa using this
  have g4 : g ^ 4 = 1 := by
    obtain ⟨a, b⟩ := g
    simp only [Zsqrtd.norm] at nn
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
    interval_cases a <;> interval_cases b <;> first | (norm_num at nn; done) | decide
  rw [e, ← map_pow, g4, map_one]

end APFSib.K3OnTheOccupant

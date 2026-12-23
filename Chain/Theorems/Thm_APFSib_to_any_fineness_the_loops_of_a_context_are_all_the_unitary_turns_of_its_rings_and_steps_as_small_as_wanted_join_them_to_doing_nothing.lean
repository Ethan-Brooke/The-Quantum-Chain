/-
name: APFSib_to_any_fineness_the_loops_of_a_context_are_all_the_unitary_turns_of_its_rings_and_steps_as_small_as_wanted_join_them_to_doing_nothing
title: To any fineness the loops of a context are all the unitary turns of its rings, and steps as small as wanted join them to doing nothing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. cay_turns, unitary_is_cay, cay_of_fractions_is_a_loops_turn: Cayley's turn of a turning matrix of Gaussian fractions is what some loop does.
 2. the_loops_close_to_all_unitary_turns: the closure of the turns that loops make is every unitary matrix of the rings. No Lie import is used.
 3. all_unitary_turns_are_joined: a path without a break joins any two of them.
 4. loops_are_joined_by_steps_as_small_as_wanted: from doing nothing to any loop there is a chain of loops, each step as small as is asked.
note: The loops' own turns are the Gaussian fractions, and are not all the unitary turns. The closure is. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Theorems.Thm_APFSib_the_loops_are_a_group_told_apart_by_completed_scores_and_the_common_turns_they_make_come_as_near_as_wanted_to_the_whole_circle_which_single_runs_do_not
import Theorems.Thm_APFSib_a_loop_is_a_family_that_its_walk_back_undoes_to_every_completed_score_and_loops_done_one_after_another_or_walked_back_are_loops
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

open scoped ComplexOrder in
theorem one_add_turning (K : Mt n) (h : Kᴴ = -K) : (1 + K).det ≠ 0 := by
  intro d
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
  have a : K *ᵥ v = -v := by
    rw [add_mulVec, one_mulVec] at hv; exact eq_neg_of_add_eq_zero_right hv
  have b : star (K *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (Kᴴ *ᵥ v) := by rw [star_mulVec, dotProduct_mulVec]
  rw [h, neg_mulVec, a, neg_neg, star_neg, neg_dotProduct] at b
  have c : star v ⬝ᵥ v = 0 := self_eq_neg.1 b.symm
  exact v0 (dotProduct_star_self_eq_zero.1 c)

theorem one_sub_turning (K : Mt n) (h : Kᴴ = -K) : (1 - K).det ≠ 0 := by
  have := one_add_turning (-K) (by rw [conjTranspose_neg, h])
  rwa [← sub_eq_add_neg] at this

theorem cay_mul (K : Mt n) (h : (1 + K).det ≠ 0) : cay K * (1 + K) = 1 - K := by
  rw [cay, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.mul_one]

theorem cancel (A B D : Mt n) (h : D.det ≠ 0) (e : A * D = B * D) : A = B := by
  have := congrArg (· * D⁻¹) e
  simpa [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h)] using this

theorem cancel_left (A B D : Mt n) (h : D.det ≠ 0) (e : D * A = D * B) : A = B := by
  have := congrArg (D⁻¹ * ·) e
  simpa [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)] using this

theorem cay_turns (K : Mt n) (h : Kᴴ = -K) : (cay K)ᴴ * cay K = 1 := by
  have p := one_add_turning K h
  have q := one_sub_turning K h
  have a := cay_mul K p
  have b := congrArg conjTranspose a
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_sub, conjTranspose_one, h, sub_neg_eq_add, ← sub_eq_add_neg] at b
  apply cancel _ _ _ p
  apply cancel_left _ _ _ q
  calc (1 - K) * ((cay K)ᴴ * cay K * (1 + K)) = ((1 - K) * (cay K)ᴴ) * (cay K * (1 + K)) := by simp only [Matrix.mul_assoc]
    _ = (1 + K) * (1 - K) := by rw [a, b]
    _ = (1 - K) * (1 * (1 + K)) := by noncomm_ring

/-- Every unitary matrix that has no half turn in it is Cayley's of a turning one. -/
theorem unitary_is_cay (V : Mt n) (u : Vᴴ * V = 1) (h : (1 + V).det ≠ 0) : (cay V)ᴴ = -cay V ∧ cay (cay V) = V := by
  have a := cay_mul V h
  have s : (cay V)ᴴ = -cay V := by
    have b := congrArg conjTranspose a
    rw [conjTranspose_mul, conjTranspose_add, conjTranspose_sub, conjTranspose_one] at b
    have h' : (1 + Vᴴ).det ≠ 0 := by
      have t : (1 + Vᴴ).det = star (1 + V).det := by rw [← det_conjTranspose, conjTranspose_add, conjTranspose_one]
      rw [t]; exact star_ne_zero.2 h
    apply cancel _ _ _ h
    apply cancel_left _ _ _ h'
    have l : (1 + Vᴴ) * ((cay V)ᴴ * (1 + V)) = V - Vᴴ := by
      rw [← Matrix.mul_assoc, b, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, u]; abel
    have r : (1 + Vᴴ) * (-cay V * (1 + V)) = V - Vᴴ := by
      rw [Matrix.neg_mul, a, Matrix.mul_neg, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, u]; abel
    rw [l, r]
  refine ⟨s, ?_⟩
  have p := one_add_turning (cay V) s
  apply cancel _ _ _ p
  apply cancel _ _ _ h
  rw [cay_mul _ p]
  calc (1 - cay V) * (1 + V) = (1 + V) - cay V * (1 + V) := by noncomm_ring
    _ = V * ((1 + V) + cay V * (1 + V)) := by rw [a]; noncomm_ring
    _ = V * (1 + cay V) * (1 + V) := by noncomm_ring

theorem cay_continuous_at (K : Mt n) (h : (1 + K).det ≠ 0) : ContinuousAt (cay (n := n)) K := by
  have a : ContinuousAt (fun K : Mt n => 1 + K) K := by fun_prop
  have b : ContinuousAt (Inv.inv : Mt n → Mt n) (1 + K) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h
  have c : ContinuousAt (fun K : Mt n => (1 + K)⁻¹) K := ContinuousAt.comp (g := Inv.inv) (f := fun K : Mt n => 1 + K) b a
  exact ContinuousAt.mul (by fun_prop) c

/-- **1. Cayley's turn of a turning matrix of Gaussian fractions is what some loop does.** -/
theorem cay_of_fractions_is_a_loops_turn (N : Matrix (Fin n) (Fin n) GaussianInt) (hN : Nᴴ = -N) (c : ℕ) (hc : 1 ≤ c) :
    ∃ L S, LoopNum L S ∧ turnOf L S = cay (((c : ℝ)⁻¹) • N.map GaussianInt.toComplex) := by
  set A : Mt n := ((c : ℝ)⁻¹) • N.map GaussianInt.toComplex with hA
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have mapH : (N.map GaussianInt.toComplex)ᴴ = -N.map GaussianInt.toComplex := by
    ext i j
    have := congrFun (congrFun hN i) j
    simp only [conjTranspose_apply, Matrix.neg_apply, Matrix.map_apply] at this ⊢
    rw [← map_neg, ← this, GaussianInt.toComplex_star]; rfl
  have skew : Aᴴ = -A := by rw [hA, conjTranspose_smul, star_trivial, mapH, smul_neg]
  let P : Matrix (Fin n) (Fin n) GaussianInt := (c : GaussianInt) • 1 + N
  let Q : Matrix (Fin n) (Fin n) GaussianInt := (c : GaussianInt) • 1 - N
  have hP : P.map GaussianInt.toComplex = (c : ℝ) • (1 + A) := by
    rw [hA, smul_add, smul_smul, mul_inv_cancel₀ c0, one_smul]; ext i j
    simp only [P, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul]
    split_ifs <;> simp
  have hQ : Q.map GaussianInt.toComplex = (c : ℝ) • (1 - A) := by
    rw [hA, smul_sub, smul_smul, mul_inv_cancel₀ c0, one_smul]; ext i j
    simp only [Q, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub, map_mul]
    split_ifs <;> simp
  have p := one_add_turning A skew
  have d0 : P.det ≠ 0 := by
    intro z
    have : (P.map GaussianInt.toComplex).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]
    rw [hP, show ((c : ℝ) • (1 + A) : Mt n) = (c : ℂ) • (1 + A) by ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; rfl, det_smul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact pow_ne_zero _ (by exact_mod_cast c0) h
    · exact p h
  have pos : 0 < P.det.norm := GaussianInt.norm_pos.2 d0
  have cast : ((P.det.norm.toNat : ℕ) : ℝ) = (P.det.norm : ℝ) := by
    have : ((P.det.norm.toNat : ℕ) : ℤ) = P.det.norm := Int.toNat_of_nonneg pos.le
    exact_mod_cast this
  let M : Matrix (Fin n) (Fin n) GaussianInt := star P.det • (Q * P.adjugate)
  have MP : M * P = (P.det.norm : GaussianInt) • Q := by
    simp only [M]
    rw [Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm, ← Zsqrtd.norm_eq_mul_conj]
  have e : cay A = ((P.det.norm.toNat : ℕ) : ℝ)⁻¹ • M.map GaussianInt.toComplex := by
    apply cancel _ _ _ p
    rw [cay_mul _ p]
    have k := congrArg (fun X : Matrix (Fin n) (Fin n) GaussianInt => X.map GaussianInt.toComplex) MP
    beta_reduce at k
    rw [Matrix.map_mul, hP, show ((P.det.norm : GaussianInt) • Q).map GaussianInt.toComplex = (P.det.norm : ℝ) • Q.map GaussianInt.toComplex by
      ext i j; simp [Matrix.smul_apply], hQ, Matrix.mul_smul, smul_comm (P.det.norm : ℝ)] at k
    have k2 := smul_right_injective _ c0 k
    rw [Matrix.smul_mul, k2, smul_smul, cast, inv_mul_cancel₀ (by exact_mod_cast pos.ne'), one_smul]
  obtain ⟨L, S, h, hS⟩ := (the_loops_turns_are_the_gaussian_unitaries (cay A)).2 ⟨cay_turns A skew, _, M, by omega, e⟩
  exact ⟨L, S, h, hS⟩

/-- **2. For every matrix there is a common turn after which it has no half turn in it.** -/
theorem a_common_turn_takes_the_half_turns_out (hn : 1 ≤ n) (Un : Mt n) :
    ∃ z : ℂ, CommonTurn n z ∧ ‖z‖ = 1 ∧ (1 + z • Un).det ≠ 0 := by
  let g : ℂ := (3 + 4 * Complex.I) / 5
  obtain ⟨j, _, h1, h2⟩ := three_and_four_against_five (n := n)
  have hg : CommonTurn n g := ⟨5, _, h1, h2⟩
  have gn := a_common_turn_has_size_one hn g hg
  have g0 : g ≠ 0 := by intro h; rw [h] at gn; simp at gn
  have pw : ∀ k : ℕ, CommonTurn n (g ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨1, [[]], loop_nothing, by simp [turnOf, runNum, ract]⟩
    | succ k ih =>
        obtain ⟨L, S, a, b⟩ := ih
        obtain ⟨L', S', a', b'⟩ := hg
        refine ⟨L' * L, then_ S S', loop_then L L' S S' a a', ?_⟩
        rw [turnOf, then_num]
        have : (((L' * L : ℕ) : ℝ)⁻¹) • (runNum S' * runNum S) = turnOf L' S' * turnOf L S := by
          rw [turnOf, turnOf, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rw [mul_inv]
        rw [this, b, b', Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ, mul_comm]
  have inj : Function.Injective fun k : ℕ => -(g ^ k)⁻¹ := by
    intro a b hab
    have hab : g ^ a = g ^ b := by simpa using hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine the_gate_never_comes_back (b - a) (by omega) ?_
      have : g ^ a * g ^ (b - a) = g ^ a * 1 := by rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, hab]
      exact mul_left_cancel₀ (pow_ne_zero _ g0) this
    · refine the_gate_never_comes_back (a - b) (by omega) ?_
      have : g ^ b * g ^ (a - b) = g ^ b * 1 := by rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, hab]
      exact mul_left_cancel₀ (pow_ne_zero _ g0) this
  have inf : (Set.range fun k : ℕ => -(g ^ k)⁻¹).Infinite := Set.infinite_range_of_injective inj
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := inf.exists_notMem_finset (Matrix.charpoly Un).roots.toFinset
  refine ⟨g ^ k, pw k, by rw [norm_pow, gn, one_pow], fun d => hk ?_⟩
  have z0 := pow_ne_zero k g0
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic Un).ne_zero, Polynomial.IsRoot, eval_charpoly]
  have : (scalar (Fin n) (-(g ^ k)⁻¹) - Un : Mt n) = (-(g ^ k)⁻¹) • (1 + g ^ k • Un) := by
    rw [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ z0, neg_one_smul, ← sub_eq_add_neg]; congr 1
    ext a b; simp [Matrix.scalar_apply, diagonal_apply, Matrix.one_apply]
  rw [this, det_smul, d, mul_zero]

theorem loop_turns_mul (Un V : Mt n) (hU : Un ∈ LoopTurns n) (hV : V ∈ LoopTurns n) : Un * V ∈ LoopTurns n := by
  obtain ⟨L, S, h, rfl⟩ := hU
  obtain ⟨L', S', h', rfl⟩ := hV
  refine ⟨L * L', then_ S' S, loop_then L' L S' S h' h, ?_⟩
  rw [turnOf, then_num, turnOf, turnOf, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rw [mul_inv]

theorem size_one_inv (z : ℂ) (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h]; norm_num

/-- **3. To any fineness, the loops are all the unitary turns.** -/
theorem the_loops_close_to_all_unitary_turns (hn : 1 ≤ n) : closure (LoopTurns n) = {Un : Mt n | Unᴴ * Un = 1} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨L, S, h, rfl⟩; exact turnOf_unitary L S h
  · intro Un u
    obtain ⟨z, hz, zn, hd⟩ := a_common_turn_takes_the_half_turns_out hn Un
    have zz := size_one_inv z zn
    set V : Mt n := z • Un with hV
    have vu : Vᴴ * V = 1 := by
      rw [hV, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zz, one_smul]; exact u
    obtain ⟨sk, back'⟩ := unitary_is_cay V vu hd
    set K := cay V with hK
    let R : ℕ → Matrix (Fin n) (Fin n) GaussianInt := fun m i j => ⟨round ((m : ℝ) * (K i j).re), round ((m : ℝ) * (K i j).im)⟩
    let N : ℕ → Matrix (Fin n) (Fin n) GaussianInt := fun m => R m - (R m)ᴴ
    have hN : ∀ m, (N m)ᴴ = -N m := fun m => by simp only [N]; rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
    have lr : ∀ i j, Filter.Tendsto (fun m : ℕ => ((m : ℂ)⁻¹) * (R m i j).toComplex) Filter.atTop (nhds (K i j)) := by
      intro i j
      have := (tendsto_pi_nhds.1 (tendsto_rounded (fun _ : Fin 1 => K i j))) 0
      simpa using this
    have lim : Filter.Tendsto (fun m : ℕ => ((((2 * m : ℕ) : ℝ)⁻¹) • (N m).map GaussianInt.toComplex : Mt n)) Filter.atTop (nhds K) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      have a := (lr i j).sub (((continuous_star (R := ℂ)).tendsto _).comp (lr j i))
      have b := a.const_mul (2⁻¹ : ℂ)
      have kk : (2⁻¹ : ℂ) * (K i j - star (K j i)) = K i j := by
        have := congrFun (congrFun sk i) j
        rw [conjTranspose_apply, Matrix.neg_apply] at this
        rw [this]; ring
      rw [kk] at b
      refine b.congr fun m => ?_
      simp only [N, Function.comp, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, conjTranspose_apply, map_sub, Complex.real_smul]
      rw [show GaussianInt.toComplex (star (R m j i)) = star (GaussianInt.toComplex (R m j i)) from GaussianInt.toComplex_star _]
      simp only [star_mul', Complex.star_def, map_inv₀, Complex.conj_natCast]
      push_cast; rw [mul_inv]; ring
    have l2 := (cay_continuous_at K (one_add_turning K sk)).tendsto.comp lim
    rw [back'] at l2
    have zinv : CommonTurn n (star z) := by
      obtain ⟨L, S, h, e⟩ := hz
      refine ⟨L, back S, loop_back L S h, ?_⟩
      rw [(a_loop_keeps_the_ledger_form L S h).1, e, conjTranspose_smul, conjTranspose_one]
    have l3 := l2.const_smul (star z)
    rw [show star z • V = Un by rw [hV, smul_smul, zz, one_smul]] at l3
    refine mem_closure_of_tendsto l3 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    obtain ⟨L, S, h, e⟩ := cay_of_fractions_is_a_loops_turn (N m) (hN m) (2 * m) (by omega)
    obtain ⟨L', S', h', e'⟩ := zinv
    have := loop_turns_mul _ _ ⟨L', S', h', e'⟩ ⟨L, S, h, e⟩
    simpa [Matrix.smul_mul] using this

/-- **4. And they are joined:** a path without a break goes from doing nothing to each, through turns only. -/
theorem all_unitary_turns_are_joined (hn : 1 ≤ n) : IsPathConnected {Un : Mt n | Unᴴ * Un = 1} := by
  refine ⟨1, by simp, fun {Un} u => ?_⟩
  obtain ⟨z, _, zn, hd⟩ := a_common_turn_takes_the_half_turns_out hn Un
  have zz := size_one_inv z zn
  have vu : (z • Un)ᴴ * (z • Un) = 1 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zz, one_smul]; exact u
  obtain ⟨sk, back'⟩ := unitary_is_cay (z • Un) vu hd
  set K := cay (z • Un)
  have skt : ∀ t : ℝ, (t • K)ᴴ = -(t • K) := fun t => by rw [conjTranspose_smul, star_trivial, sk, smul_neg]
  let f : ℝ → Mt n := fun t => Complex.exp ((t * Complex.arg (star z) : ℝ) * Complex.I) • cay (t • K)
  have fc : Continuous f := by
    have e1 : Continuous fun t : ℝ => Complex.exp ((t * Complex.arg (star z) : ℝ) * Complex.I) := by fun_prop
    refine Continuous.smul e1 (continuous_iff_continuousAt.2 fun t => ?_)
    exact ContinuousAt.comp (g := cay) (f := fun t : ℝ => t • K) (cay_continuous_at _ (one_add_turning _ (skt t))) (by fun_prop)
  have f0 : f 0 = 1 := by simp [f, cay]
  have f1 : f 1 = Un := by
    have : Complex.exp ((1 * Complex.arg (star z) : ℝ) * Complex.I) = star z := by
      have := Complex.norm_mul_exp_arg_mul_I (star z)
      rwa [norm_star, zn, Complex.ofReal_one, one_mul, ← one_mul (Complex.arg (star z))] at this
    simp only [f]; rw [this, one_smul, back', smul_smul, zz, one_smul]
  refine ⟨⟨⟨fun t => f t, fc.comp continuous_subtype_val⟩, by simp [f0], by simp [f1]⟩, fun t => ?_⟩
  show (f t)ᴴ * f t = 1
  simp only [f]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cay_turns _ (skt t),
    size_one_inv _ (Complex.norm_exp_ofReal_mul_I _), one_smul]

/-- A path without a break, and points of `D` as near as wanted to all of it, give a chain in `D`. -/
theorem chain_beside_a_path {X : Type*} [PseudoMetricSpace X] (G : unitInterval → X) (hG : Continuous G) (D : Set X)
    (h0 : G 0 ∈ D) (h1 : G 1 ∈ D) (hD : ∀ t, G t ∈ closure D) (d : ℝ) (hd : 0 < d) :
    ∃ (N : ℕ) (c : ℕ → X), c 0 = G 0 ∧ c N = G 1 ∧ (∀ k, c k ∈ D) ∧ ∀ k, k < N → dist (c (k + 1)) (c k) < d := by
  have uc : UniformContinuous G := CompactSpace.uniformContinuous_of_continuous hG
  obtain ⟨r, hr, close⟩ := Metric.uniformContinuous_iff.1 uc (d / 3) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
  have M0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  let t : ℕ → unitInterval := fun k => Set.projIcc 0 1 zero_le_one ((k : ℝ) / M)
  choose a ha hb using fun k => Metric.mem_closure_iff.1 (hD (t k)) (d / 3) (by positivity)
  have t0 : t 0 = 0 := by simp [t]
  have tM : t M = 1 := by simp [t, div_self M0.ne']
  let c : ℕ → X := fun k => if k = 0 then G 0 else if k = M then G 1 else a k
  have cn : ∀ k, dist (G (t k)) (c k) < d / 3 := by
    intro k
    by_cases k0 : k = 0
    · have : c k = G (t k) := by rw [k0, t0]; simp [c]
      rw [this, dist_self]; positivity
    · by_cases kM : k = M
      · have : c k = G (t k) := by rw [kM, tM]; simp [c, ← kM, k0]
        rw [this, dist_self]; positivity
      · simp only [c, k0, kM, if_false]; exact hb k
  have M1 : M ≠ 0 := by rintro rfl; simp at M0
  refine ⟨M, c, by simp [c], by simp [c, M1], fun k => ?_, fun k _ => ?_⟩
  · simp only [c]; split_ifs
    · exact h0
    · exact h1
    · exact ha k
  · have s : dist (G (t (k + 1))) (G (t k)) < d / 3 := by
      refine close ?_
      refine lt_of_le_of_lt ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _) ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div]; push_cast
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      rw [div_lt_iff₀ M0]; rw [div_lt_iff₀ hr] at hM; linarith
    have x := dist_triangle4 (c (k + 1)) (G (t (k + 1))) (G (t k)) (c k)
    have y := cn (k + 1); rw [dist_comm] at y
    have := cn k; linarith

/-- **5. The loops' own turns are joined to any fineness:** between doing nothing and any of them there is a chain of loops'
turns, each step smaller, at every entry, than whatever is asked. -/
theorem loops_are_joined_by_steps_as_small_as_wanted (hn : 1 ≤ n) (Un : Mt n) (hU : Un ∈ LoopTurns n) (d : ℝ) (hd : 0 < d) :
    ∃ (N : ℕ) (c : ℕ → Mt n), c 0 = 1 ∧ c N = Un ∧ (∀ k, c k ∈ LoopTurns n) ∧ ∀ k, k < N → ∀ i j, ‖c (k + 1) i j - c k i j‖ < d := by
  have cl := the_loops_close_to_all_unitary_turns (n := n) hn
  have uU : Unᴴ * Un = 1 := by obtain ⟨L, S, h, rfl⟩ := hU; exact turnOf_unitary L S h
  obtain ⟨γ, hγ⟩ := (all_unitary_turns_are_joined (n := n) hn).joinedIn 1 (by simp) Un uU
  obtain ⟨N, c, a, b, e, f⟩ := chain_beside_a_path (X := Fin n → Fin n → ℂ) (fun t => γ t) γ.continuous (LoopTurns n)
    (by have : γ 0 = 1 := γ.source
        show (γ 0 : Mt n) ∈ LoopTurns n
        rw [this]; exact ⟨1, [[]], loop_nothing, by simp [turnOf, runNum, ract]⟩)
    (by have : γ 1 = Un := γ.target
        show (γ 1 : Mt n) ∈ LoopTurns n
        rw [this]; exact hU)
    (fun t => by have := hγ t; rw [← cl] at this; exact this) d hd
  refine ⟨N, c, a.trans γ.source, b.trans γ.target, e, fun k hk i j => ?_⟩
  rw [← dist_eq_norm]
  exact lt_of_le_of_lt ((dist_le_pi_dist (c (k + 1) i) (c k i) j).trans (dist_le_pi_dist (c (k + 1)) (c k) i)) (f k hk)

end APFSib.K3OnTheOccupant

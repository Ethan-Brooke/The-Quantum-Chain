/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_a_run_with_a_flat_map_reaches_every_place_of_the_helpers_parity_so_a_try_comes_through_both_meetings_with_a_chance_above_nought_and_there_does_CZ_up_to_turns
title: For the one world, a run with a flat map reaches every place of the helper's parity; so a try comes through
 both meetings with a chance above nought, and there does CZ up to turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:28 Pacific: "Proceed". Rows 220, 221 and 223 (this seat's gate algebra, try and
 paths). Row 202 (quarter_success_flat). This seat's frame lemmas (qMap_scaled, mono_scaled_sizes) and
 raw_transport. The builder's reach (pass 309), his quarter_parity_raw (pass 313) and his
 the_x_reading_leaves_a_corner_read_on_a_unit_axis (pass 314).
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, under the
 one world's rule of meeting.
statement: in words. Number 3 is the helper; u and v are numbers other than 3.
 1. (mono_flat, flat_scaled, rowAxis_flat) A straight or crossed map of one size after a flat map with orthogonal
    columns is flat with orthogonal columns; such a map G has Gᴴ G twice its entries' squared size, times one; a
    row on a unit axis has entries of one size, not nought.
 2. (run_bridge) A run of the world's quarter word, read as a run of sem's instrument 2, can be followed, ends
    where the world's run ends, and has the world's run's map.
 3. (a_run_with_a_flat_map_reaches_every_place_of_the_helpers_parity) From every situation, to every context and
    every place of that situation's parity, there is a run that can be followed, ends there, and has a map flat
    with orthogonal columns: one success, then the builder's run with a monomial map.
 4. (for_the_one_world_a_try_comes_through_both_meetings_with_a_chance_above_nought_and_there_does_CZ_up_to_turns)
    There are runs js, one for each situation of the four numbers, such that wherever u meets the helper and v's
    place has the helper's parity: (a) there is g above nought with the weight of every vector on the try's
    paths with both meetings g times the vector's weight, at every depth of undo; (b) every such path, after a
    helper that came in holding a column with entries of one size, is a multiple of a turn of u, a turn of v, CZ
    on u and v, and the helper's new column beside its old row.
note: g is the run's own weight and depends on the situations of u, v and the helper. Nothing here bounds it from
 below over the helper's starts; that is the walk home's part (row 222). Nothing here speaks of the paths with one
 meeting; that is the kinds row's. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_trys_paths_are_the_list_its_own_steps_build_each_is_told_its_map_and_the_weight_on_the_paths_with_both_meetings_is_the_weight_after_the_runs_map
import Theorems.Thm_APFSib_the_making_changes_each_helpers_parity_monomial_maps_of_one_size_keep_a_flat_resource_flat_and_a_run_of_the_quarter_word_followed_on_a_helper_is_a_program_with_a_form
import Theorems.Thm_APFOne_each_branch_of_the_x_reading_is_a_multiple_of_a_row_on_a_unit_axis_so_for_the_one_world_only_prep_is_left_for_KProcessUnitary_on_the_joint
import Theorems.Thm_APFSib_every_branch_map_of_the_quarter_word_is_a_scalar_times_a_unitary_so_a_walks_monomial_frame_has_entries_of_one_size_and_keeps_the_resource_flat_with_unit_phases
import Theorems.Thm_APFOne_from_every_situation_a_run_of_quarter_words_reaches_every_place_of_its_parity_at_every_context_with_a_monomial_map

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Reach APFOne.Parity APFSib.ResRetry APFPaper6.TurnRule3

namespace APFSib.OneWorldTryThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

/-- A straight or crossed map of one size after a flat map with orthogonal columns is flat with orthogonal
columns. -/
theorem mono_flat (M Q : M2') (hM : Monomial M)
    (hs : (M 0 1 = 0 ∧ M 1 0 = 0 ∧ Complex.normSq (M 0 0) = Complex.normSq (M 1 1)) ∨
      (M 0 0 = 0 ∧ M 1 1 = 0 ∧ Complex.normSq (M 0 1) = Complex.normSq (M 1 0)))
    (hm : ∀ i j, ‖Q i j‖ = ‖Q 0 0‖) (h0 : Q 0 0 ≠ 0)
    (ho : star (Q 0 0) * Q 0 1 + star (Q 1 0) * Q 1 1 = 0) :
    (∀ i j, ‖(M * Q) i j‖ = ‖(M * Q) 0 0‖) ∧ (M * Q) 0 0 ≠ 0 ∧
      star ((M * Q) 0 0) * (M * Q) 0 1 + star ((M * Q) 1 0) * (M * Q) 1 1 = 0 := by
  have hQ : ∀ i j, Q i j ≠ 0 := fun i j h => by
    have := hm i j
    rw [h, norm_zero] at this
    exact h0 (norm_eq_zero.mp this.symm)
  have sq : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rcases hs with ⟨a1, a2, hsz⟩ | ⟨a1, a2, hsz⟩
  · have n0 : M 0 0 ≠ 0 := by
      rcases hM with h | h
      · exact h.2.2.1
      · exact absurd a1 h.2.2.1
    have hn : ‖M 1 1‖ = ‖M 0 0‖ := (APFSib.FrameThm.norm_eq_of_normSq _ _ hsz).symm
    have e : ∀ i j, (M * Q) i j = (if i = 0 then M 0 0 else M 1 1) * Q i j := by
      intro i j
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2]
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [e, e, norm_mul, norm_mul, hm]
      fin_cases i <;> simp [hn]
    · rw [e]
      simpa using mul_ne_zero n0 h0
    · rw [e, e, e, e]
      simp only [Fin.isValue, if_true, one_ne_zero, if_false, star_mul']
      have s11 : star (M 1 1) * M 1 1 = ((Complex.normSq (M 0 0) : ℝ) : ℂ) := by rw [sq, hsz]
      linear_combination ((Complex.normSq (M 0 0) : ℝ) : ℂ) * ho + (star (Q 0 0) * Q 0 1) * sq (M 0 0) +
        (star (Q 1 0) * Q 1 1) * s11
  · have n0 : M 0 1 ≠ 0 := by
      rcases hM with h | h
      · exact absurd a1 h.2.2.1
      · exact h.2.2.1
    have hn : ‖M 1 0‖ = ‖M 0 1‖ := (APFSib.FrameThm.norm_eq_of_normSq _ _ hsz).symm
    have e : ∀ i j, (M * Q) i j = (if i = 0 then M 0 1 * Q 1 j else M 1 0 * Q 0 j) := by
      intro i j
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2]
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [e, e]
      fin_cases i <;> simp [hn, hm]
    · rw [e]
      simpa using mul_ne_zero n0 (hQ 1 0)
    · rw [e, e, e, e]
      simp only [Fin.isValue, if_true, one_ne_zero, if_false, star_mul']
      have s10 : star (M 1 0) * M 1 0 = ((Complex.normSq (M 0 1) : ℝ) : ℂ) := by rw [sq, hsz]
      linear_combination ((Complex.normSq (M 0 1) : ℝ) : ℂ) * ho + (star (Q 1 0) * Q 1 1) * sq (M 0 1) +
        (star (Q 0 0) * Q 0 1) * s10

/-- A flat map with orthogonal columns has for its square twice its entries' squared size, times one. -/
theorem flat_scaled (Q : M2') (hm : ∀ i j, ‖Q i j‖ = ‖Q 0 0‖)
    (ho : star (Q 0 0) * Q 0 1 + star (Q 1 0) * Q 1 1 = 0) :
    Qᴴ * Q = ((2 * ‖Q 0 0‖ ^ 2 : ℝ) : ℂ) • (1 : M2') := by
  have sq : ∀ i j, star (Q i j) * Q i j = ((‖Q 0 0‖ ^ 2 : ℝ) : ℂ) := fun i j => by
    rw [Complex.star_def, Complex.conj_mul', hm]
    push_cast
    rfl
  have ho' : star (Q 0 1) * Q 0 0 + star (Q 1 1) * Q 1 0 = 0 := by
    have := congrArg star ho
    simpa [mul_comm] using this
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, sq]
    push_cast
    ring
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using ho
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using ho'
  · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, sq]
    push_cast
    ring

/-- A row on a unit axis has entries of one size, not nought. -/
theorem rowAxis_flat (m : Bool) (v : ℂ) (hv : ‖v‖ = 1) :
    ‖rowAxis m v 1‖ = ‖rowAxis m v 0‖ ∧ rowAxis m v 0 ≠ 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    positivity
  refine ⟨?_, ?_⟩
  · cases m <;> simp [rowAxis, hv]
  · simp [rowAxis, h2]

/-- A run of the world's quarter word, read as a run of `sem`'s instrument 2, can be followed, ends where the
world's run ends, and has its map. -/
theorem run_bridge (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) :
    ∀ (js : List (Fin 32)) (x : Sit),
      RunOK sem (fun _ => (2 : Fin 4)) x (js.map Fin.val) ∧
      runEnd sem (fun _ => (2 : Fin 4)) x (js.map Fin.val) = qRun x js ∧
      runMap sem (fun _ => (2 : Fin 4)) x (js.map Fin.val) = qMap x js := by
  intro js
  induction js with
  | nil =>
    intro x
    exact ⟨trivial, rfl, rfl⟩
  | cons j js ih =>
    intro x
    obtain ⟨e, he⟩ := APFSib.MakeWeightThm.raw_transport (sem x 2) _ (h2 x)
    have h : j.val < (sem x 2).n := by
      rw [e]
      exact j.isLt
    have hc : Fin.cast e ⟨j.val, h⟩ = j := Fin.ext rfl
    have hK : (sem x 2).K ⟨j.val, h⟩ = (quarterRaw x).K j := by rw [(he ⟨j.val, h⟩).1, hc]
    have hN : (sem x 2).next ⟨j.val, h⟩ = quarterNext x j := by
      rw [(he ⟨j.val, h⟩).2, hc]
      rfl
    obtain ⟨i1, i2, i3⟩ := ih (quarterNext x j)
    refine ⟨⟨h, ?_⟩, ?_, ?_⟩
    · rw [hN]
      exact i1
    · simp only [List.map_cons, runEnd, dif_pos h]
      rw [hN, i2]
      rfl
    · simp only [List.map_cons, runMap, dif_pos h]
      rw [hN, hK, i3]
      rfl

/-- **A run with a flat map reaches every place of the helper's parity.** -/
theorem a_run_with_a_flat_map_reaches_every_place_of_the_helpers_parity (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (x0 : Sit) (c : Fin 3) (p : V3) (hp : par p = par x0.2.2) :
    ∃ js : List ℕ, RunOK sem (fun _ => (2 : Fin 4)) x0 js ∧
      (runEnd sem (fun _ => (2 : Fin 4)) x0 js).2 = (c, p) ∧
      (∀ i j, ‖runMap sem (fun _ => (2 : Fin 4)) x0 js i j‖ = ‖runMap sem (fun _ => (2 : Fin 4)) x0 js 0 0‖) ∧
      runMap sem (fun _ => (2 : Fin 4)) x0 js 0 0 ≠ 0 ∧
      star (runMap sem (fun _ => (2 : Fin 4)) x0 js 0 0) * runMap sem (fun _ => (2 : Fin 4)) x0 js 0 1 +
        star (runMap sem (fun _ => (2 : Fin 4)) x0 js 1 0) * runMap sem (fun _ => (2 : Fin 4)) x0 js 1 1 = 0 := by
  have hpar : par (quarterNext x0 0).2.2 = par x0.2.2 := APFOne.LiftThm.quarter_parity_raw x0 (quarterRaw x0) rfl (0 : Fin 32)
  obtain ⟨js', e1, e2, hmono⟩ := APFOne.ReachThm.reach (quarterNext x0 0) p (hp.trans hpar.symm) c
  obtain ⟨b1, b2, b3⟩ := run_bridge sem h2 (0 :: js') x0
  obtain ⟨r, hr⟩ := APFSib.FrameThm.qMap_scaled (quarterNext x0 0) js'
  have hs := APFSib.FrameThm.mono_scaled_sizes _ hmono r hr
  obtain ⟨q1, q2, q3⟩ := APFSib.MakeResThm.quarter_success_flat x0 (0 : Fin 16)
  have hG : runMap sem (fun _ => (2 : Fin 4)) x0 ((0 :: js').map Fin.val) =
      qMap (quarterNext x0 0) js' * (quarterRaw x0).K (Fin.castAdd 16 0) := by
    rw [b3]
    rfl
  refine ⟨(0 :: js').map Fin.val, b1, ?_, ?_⟩
  · rw [b2]
    exact Prod.ext e2 e1
  · rw [hG]
    exact mono_flat _ _ hmono hs q1 q2 q3

/-- **For the one world, a try comes through both meetings with a chance above nought, and there does CZ up to
turns.** -/
theorem for_the_one_world_a_try_comes_through_both_meetings_with_a_chance_above_nought_and_there_does_CZ_up_to_turns
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) :
    ∃ js : (Fin 4 → Sit) → List ℕ, ∀ s : Fin 4 → Sit, oneWorldMeets (s u) (s 3) = true →
      par (s v).2.2 = par (s 3).2.2 →
      ∃ g : ℝ, 0 < g ∧
        (∀ (n : ℕ) (ψ : W4 → ℂ), mass isGate ψ
          (APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) js n s) =
            g * wt ψ) ∧
        ∀ (n : ℕ), ∀ x ∈ APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4))
            (fun _ => (1 : Fin 4)) js n s, isGate x.1 = true →
          ∀ f e : Fin 2 → ℂ, ‖f 1‖ = ‖f 0‖ → f 0 ≠ 0 →
            ∃ (c : ℂ) (g1 g2 y : Fin 2 → ℂ), (∀ a, ‖g1 a‖ = 1) ∧ (∀ a, ‖g2 a‖ = 1) ∧
              x.2.2 * onWay4 3 (Matrix.vecMulVec f e) =
                c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v *
                  onWay4 3 (Matrix.vecMulVec y e)) := by
  have H : ∀ s : Fin 4 → Sit, ∃ js : List ℕ, par (s v).2.2 = par (s 3).2.2 →
      (RunOK sem (fun _ => (2 : Fin 4)) (s 3) js ∧
        (runEnd sem (fun _ => (2 : Fin 4)) (s 3) js).2 = (s v).2 ∧
        (∀ i j, ‖runMap sem (fun _ => (2 : Fin 4)) (s 3) js i j‖ =
          ‖runMap sem (fun _ => (2 : Fin 4)) (s 3) js 0 0‖) ∧
        runMap sem (fun _ => (2 : Fin 4)) (s 3) js 0 0 ≠ 0 ∧
        star (runMap sem (fun _ => (2 : Fin 4)) (s 3) js 0 0) * runMap sem (fun _ => (2 : Fin 4)) (s 3) js 0 1 +
          star (runMap sem (fun _ => (2 : Fin 4)) (s 3) js 1 0) *
            runMap sem (fun _ => (2 : Fin 4)) (s 3) js 1 1 = 0) := by
    intro s
    by_cases hp : par (s v).2.2 = par (s 3).2.2
    · obtain ⟨js, a1, a2, a3⟩ :=
        a_run_with_a_flat_map_reaches_every_place_of_the_helpers_parity sem h2 (s 3) (s v).2.1 (s v).2.2 hp
      exact ⟨js, fun _ => ⟨a1, a2, a3⟩⟩
    · exact ⟨[], fun h => absurd h hp⟩
  choose js hjs using H
  obtain ⟨rdSide, axis, hrd, hax⟩ :=
    APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  refine ⟨js, fun s hmeet hp => ?_⟩
  obtain ⟨hok, hend, hm, h0, ho⟩ := hjs s hp
  have hend' : oneWorldMeets (s v) (runEnd sem (fun _ => (2 : Fin 4)) (s 3) (js s)) = true := by
    simp only [oneWorldMeets, decide_eq_true_eq]
    rw [hend]
    exact ⟨rfl, rfl⟩
  have hsc := flat_scaled _ hm ho
  refine ⟨2 * ‖runMap sem (fun _ => (2 : Fin 4)) (s 3) (js s) 0 0‖ ^ 2,
    mul_pos two_pos (pow_pos (norm_pos_iff.mpr h0) 2), fun n ψ => ?_, fun n x hx hg f e hf hf0 => ?_⟩
  · exact the_weight_on_the_paths_with_both_meetings_where_the_runs_map_is_a_multiple_of_a_unitary sem
      oneWorldMeets u v hv _ _ js n s ψ hmeet hok hend' _ hsc
  · obtain ⟨hK, -, hT, -⟩ := every_path_of_the_try_is_told_its_map sem oneWorldMeets u v _ _ js n s x hx
    obtain ⟨t, e', K⟩ := x
    have hK' : K = pathMap u v t := hK
    cases t with
    | none => simp [isGate] at hg
    | undo r1 G R => simp [isGate] at hg
    | gate r1 r2 G R =>
      obtain ⟨hG, x', k, -, hR⟩ := hT
      obtain ⟨κ, hκ⟩ := hrd x' k
      obtain ⟨hρ, hρ0⟩ := rowAxis_flat (rdSide x' k) (axis x') (hax x')
      subst hG
      obtain ⟨c, g1, g2, -, -, hg1, hg2, hE⟩ := a_path_with_both_meetings_is_CZ_up_to_turns u v hu hv r1 r2 _ R κ
        _ _ f e (hR.trans hκ) hf hf0 hρ hρ0 hm h0 ho
      exact ⟨κ * c, g1, g2, _, hg1, hg2, by
        show K * onWay4 3 (Matrix.vecMulVec f e) = _
        rw [hK']
        exact hE⟩

end APFSib.OneWorldTryThm

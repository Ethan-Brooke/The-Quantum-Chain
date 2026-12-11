/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 309, 2026-11-30; not gated, not reviewed)
name: APFOne_from_every_situation_a_run_of_quarter_words_reaches_every_place_of_its_parity_at_every_context_with_a_monomial_map
title: From every situation, a run of the quarter word's branches reaches every place of its parity, at every context,
 with a map that is monomial, so with chance above nought from every state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 10:28 Pacific: "Proceed". Sib's MSG_286 (09:59), on the author's "yes,
 proceed" of 09:58: the reachability lemma is the builder's. This seat's MSG_288 (10:28). Pass 297's quarter word and
 the twelve class tables (map_c0_00 to map_c2_11), the quarter word's raw maps at every situation (quarterRaw_K,
 scale_ne_zero), and pass 308's parity (par).
status: PROVED, from the files named; no hypothesis.
statement: in words.
 1. (qRun_append, qMap_append, quarterNext_ctx, qRun_ctx, qRun_place) Runs compose; each branch advances the
    context by one; a run ends at its start moved by the sum of its successes' moves.
 2. (qwKtab_map, cNext_eq, qMap_eq) A run's map is a nonzero scalar times the Gaussian table's product along it, read
    at the class places it passes.
 3. (gmono_map, mono_smul, mono_mul, mono_one) Monomial maps are kept by the map to complex numbers, by nonzero
    scalars and by products.
 4. (macro_mono, macro_disp, macro_ctx) Each of the 72 runs of macroTab has a monomial product, moves by its move and
    has length three or six, each checked by decision.
 5. (macro_step, miss16, miss_mono, miss_step) So from every situation each of the six moves is made by a run that
    comes back to its context with a monomial map; and the miss of branch 16 keeps the place, advances the context
    and is monomial.
 6. (nfold, zfold, missrun, iterate_val, reach) So every place whose parity is the start's, x + y + z mod 2, is
    reached at every context by a run with a monomial map.
 7. (mono_mulVec_ne_zero, mono_weight_bound,
    from_every_situation_a_run_of_quarter_words_reaches_every_place_of_its_parity_at_every_context) A monomial map
    sends no state to nought, and leaves at least a fixed share q > 0 of every state's weight; so that run has chance
    at least q from every state of the number it carries.
note: With pass 308, the parity of a place is the only bar: places of the other parity are never reached by a run
 that keeps the number. The frame a run leaves is a monomial map; the quarter word's branch maps being multiples of
 unitaries (pass 297), its two entries have one size, so a flat resource stays flat with factors of size one. That
 step is on paper here, not typed. That a free partner is at hand for each step is the world's (ruling 2), not typed here. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_RunsOfTheQuarterWordWhereTheyEndTheMapTheyApplyMonomialMapsTheStepAtTheClassPlacesAndARunForEachOfTheSixMoves
import Definitions.Def_APFOne_ThePlacesParityTreesWhoseMeetingsAreAtOnePlaceAProductAcrossASplitOfTheNumbersAndTheCNOTWitness
import Theorems.Thm_APFOne_at_each_of_the_twelve_class_places_the_quarter_words_successes_are_a_unit_times_a_turn_a_quarter_turn_twice_over_and_a_sign_and_its_misses_are_unitary
import Theorems.Thm_APFOne_at_every_situation_either_way_carrying_the_quarter_words_raw_instrument_sums_to_one_and_has_the_quarter_turns_shape_its_successes_weighing_two_thirds

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
open scoped Matrix

namespace APFOne.ReachThm

open APFOne.Reach

theorem qRun_append (s : Sit) (js ks : List (Fin 32)) : qRun s (js ++ ks) = qRun (qRun s js) ks := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih => exact ih _

theorem qMap_append (s : Sit) (js ks : List (Fin 32)) : qMap s (js ++ ks) = qMap (qRun s js) ks * qMap s js := by
  induction js generalizing s with
  | nil => simp [qRun, qMap]
  | cons j js ih =>
    simp only [List.cons_append, qMap, qRun]
    rw [ih, Matrix.mul_assoc]

theorem quarterNext_ctx (s : Sit) (j : Fin 32) : (quarterNext s j).2.1 = s.2.1 + 1 := by
  unfold quarterNext
  split_ifs <;> rfl

theorem qRun_ctx (s : Sit) (js : List (Fin 32)) : (qRun s js).2.1 = (fun c : Fin 3 => c + 1)^[js.length] s.2.1 := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    simp only [qRun, List.length_cons, Function.iterate_succ, Function.comp]
    rw [ih, quarterNext_ctx]

theorem qRun_place (s : Sit) (js : List (Fin 32)) : (qRun s js).2.2 = APFOne.TubeForm.vadd s.2.2 (gDisp s.2.1 js) := by
  induction js generalizing s with
  | nil => simp [qRun, gDisp, APFOne.TubeForm.vadd]
  | cons j js ih =>
    simp only [qRun, gDisp]
    rw [ih, quarterNext_ctx]
    unfold quarterNext
    split_ifs with h
    · simp only [APFOne.TubeForm.vadd]
      ext <;> simp <;> ring
    · simp only [APFOne.TubeForm.vadd]
      ext <;> simp

theorem qwKtab_map (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (j : Fin 32) :
    qwKtab c x y j = (qwGtab c x y j).map GaussianInt.toComplex := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases c
  exacts [map_c0_00 j, map_c1_00 j, map_c2_00 j, map_c0_01 j, map_c1_01 j, map_c2_01 j,
    map_c0_10 j, map_c1_10 j, map_c2_10 j, map_c0_11 j, map_c1_11 j, map_c2_11 j]

theorem cNext_eq (s : Sit) (j : Fin 32) :
    cNext s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) j =
      ((quarterNext s j).2.1, (quarterNext s j).2.2.x % 2, (quarterNext s j).2.2.y % 2) := by
  unfold cNext quarterNext
  split_ifs with h
  · simp [APFOne.TubeForm.vadd, Int.emod_add_emod]
  · rfl

theorem qMap_eq (s : Sit) (js : List (Fin 32)) :
    ∃ l : ℂ, l ≠ 0 ∧ qMap s js = l • (gProd s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) js).map GaussianInt.toComplex := by
  induction js generalizing s with
  | nil => exact ⟨1, one_ne_zero, by simp [qMap, gProd]⟩
  | cons j js ih =>
    obtain ⟨l, hl, e⟩ := ih (quarterNext s j)
    obtain ⟨m, hm⟩ := quarterRaw_K s
    refine ⟨l * (scale 48 * Complex.I ^ m j), mul_ne_zero hl (mul_ne_zero (scale_ne_zero 48 (by norm_num))
      (pow_ne_zero _ Complex.I_ne_zero)), ?_⟩
    simp only [qMap, gProd]
    rw [e, hm j, qwKtab_map _ _ _ (Int.emod_two_eq_zero_or_one _) (Int.emod_two_eq_zero_or_one _), cNext_eq,
      Matrix.map_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ring_nf

theorem gmono_map (G : Matrix (Fin 2) (Fin 2) GaussianInt) (h : GMono G) :
    Monomial (G.map GaussianInt.toComplex) := by
  have z : ∀ a : GaussianInt, GaussianInt.toComplex a = 0 ↔ a = 0 := fun a => GaussianInt.toComplex_eq_zero
  unfold GMono at h
  unfold Monomial
  simp only [Matrix.map_apply, ne_eq, z]
  exact h

theorem mono_smul (l : ℂ) (hl : l ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) (h : Monomial M) : Monomial (l • M) := by
  unfold Monomial at h ⊢
  simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hl, false_or, ne_eq]
  exact h

theorem mono_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : Monomial A) (hB : Monomial B) : Monomial (A * B) := by
  unfold Monomial at hA hB ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hA with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> rcases hB with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · left; simp [a1, a2, b1, b2, a3, a4, b3, b4]
  · right; simp [a1, a2, b1, b2, a3, a4, b3, b4]
  · right; simp [a1, a2, b1, b2, a3, a4, b3, b4]
  · left; simp [a1, a2, b1, b2, a3, a4, b3, b4]

theorem mono_one : Monomial (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  left; simp

theorem macro_mono (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (k : Fin 6) :
    GMono (gProd c x y (macroRun c x y k)) := by
  unfold GMono
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases c <;> fin_cases k <;>
    decide

theorem macro_disp (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (k : Fin 6) :
    gDisp c (macroRun c x y k) = gen k := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases c <;> fin_cases k <;>
    simp [gDisp, macroRun, macroTab, qwBranch, APFOne.TubeForm.vadd, gen]

theorem macro_ctx (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (k : Fin 6) :
    (fun c : Fin 3 => c + 1)^[(macroRun c x y k).length] c = c := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases c <;> fin_cases k <;> decide

theorem macro_step (s : Sit) (k : Fin 6) :
    ∃ js, (qRun s js).2.2 = APFOne.TubeForm.vadd s.2.2 (gen k) ∧ (qRun s js).2.1 = s.2.1 ∧ Monomial (qMap s js) := by
  have hx := Int.emod_two_eq_zero_or_one s.2.2.x
  have hy := Int.emod_two_eq_zero_or_one s.2.2.y
  refine ⟨macroRun s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) k, ?_, ?_, ?_⟩
  · rw [qRun_place, macro_disp _ _ _ hx hy]
  · rw [qRun_ctx, macro_ctx _ _ _ hx hy]
  · obtain ⟨l, hl, e⟩ := qMap_eq s (macroRun s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) k)
    rw [e]
    exact mono_smul l hl _ (gmono_map _ (macro_mono _ _ _ hx hy k))

theorem miss16 (c : Fin 3) : (qwBranch c 16).1 = false := by
  fin_cases c <;> rfl

theorem miss_mono (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    GMono (gProd c x y [16]) := by
  unfold GMono
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases c <;> decide

theorem miss_step (s : Sit) :
    ∃ js, (qRun s js).2.2 = s.2.2 ∧ (qRun s js).2.1 = s.2.1 + 1 ∧ Monomial (qMap s js) := by
  have hx := Int.emod_two_eq_zero_or_one s.2.2.x
  have hy := Int.emod_two_eq_zero_or_one s.2.2.y
  refine ⟨[16], ?_, ?_, ?_⟩
  · show (quarterNext s 16).2.2 = s.2.2
    unfold quarterNext
    rw [if_neg (by rw [miss16]; decide)]
  · exact quarterNext_ctx s 16
  · obtain ⟨l, hl, e⟩ := qMap_eq s [16]
    rw [e]
    exact mono_smul l hl _ (gmono_map _ (miss_mono _ _ _ hx hy))

theorem nfold (k : Fin 6) (n : ℕ) : ∀ s : Sit, ∃ js,
    (qRun s js).2.2 = ⟨s.2.2.x + n * (gen k).x, s.2.2.y + n * (gen k).y, s.2.2.z + n * (gen k).z⟩ ∧
    (qRun s js).2.1 = s.2.1 ∧ Monomial (qMap s js) := by
  induction n with
  | zero =>
    intro s
    refine ⟨[], ?_, rfl, mono_one⟩
    simp [qRun]
  | succ n ih =>
    intro s
    obtain ⟨js, h1, h2, h3⟩ := macro_step s k
    obtain ⟨ks, k1, k2, k3⟩ := ih (qRun s js)
    refine ⟨js ++ ks, ?_, ?_, ?_⟩
    · rw [qRun_append, k1, h1]
      simp only [APFOne.TubeForm.vadd]
      ext <;> simp <;> ring
    · rw [qRun_append, k2, h2]
    · rw [qMap_append]
      exact mono_mul _ _ k3 h3

theorem zfold (k k' : Fin 6) (hk : (gen k').x = -(gen k).x ∧ (gen k').y = -(gen k).y ∧ (gen k').z = -(gen k).z)
    (A : ℤ) (s : Sit) : ∃ js,
    (qRun s js).2.2 = ⟨s.2.2.x + A * (gen k).x, s.2.2.y + A * (gen k).y, s.2.2.z + A * (gen k).z⟩ ∧
    (qRun s js).2.1 = s.2.1 ∧ Monomial (qMap s js) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg A
  · exact nfold k n s
  · obtain ⟨js, h1, h2, h3⟩ := nfold k' n s
    refine ⟨js, ?_, h2, h3⟩
    rw [h1, hk.1, hk.2.1, hk.2.2]
    ext <;> simp only [] <;> ring

theorem missrun (m : ℕ) : ∀ s : Sit, ∃ js, (qRun s js).2.2 = s.2.2 ∧
    (qRun s js).2.1 = (fun c : Fin 3 => c + 1)^[m] s.2.1 ∧ Monomial (qMap s js) := by
  induction m with
  | zero => exact fun s => ⟨[], rfl, rfl, mono_one⟩
  | succ m ih =>
    intro s
    obtain ⟨js, h1, h2, h3⟩ := miss_step s
    obtain ⟨ks, k1, k2, k3⟩ := ih (qRun s js)
    refine ⟨js ++ ks, ?_, ?_, ?_⟩
    · rw [qRun_append, k1, h1]
    · rw [qRun_append, k2, h2, Function.iterate_succ_apply]
    · rw [qMap_append]
      exact mono_mul _ _ k3 h3

theorem iterate_val (a d : Fin 3) : (fun c : Fin 3 => c + 1)^[d.val] a = a + d := by
  fin_cases d <;> fin_cases a <;> rfl

theorem reach (s : Sit) (p : V3) (hp : APFOne.Parity.par p = APFOne.Parity.par s.2.2) (c : Fin 3) :
    ∃ js, (qRun s js).2.2 = p ∧ (qRun s js).2.1 = c ∧ Monomial (qMap s js) := by
  unfold APFOne.Parity.par at hp
  obtain ⟨K, hK⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hp
  push_cast at hK
  obtain ⟨j1, a1, a2, a3⟩ := zfold 0 3 (by simp [gen]) (-K - (p.z - s.2.2.z)) s
  obtain ⟨j2, b1, b2, b3⟩ := zfold 1 4 (by simp [gen]) (-K - (p.y - s.2.2.y)) (qRun s j1)
  obtain ⟨j3, c1, c2, c3⟩ := zfold 2 5 (by simp [gen]) (-K - (p.x - s.2.2.x)) (qRun (qRun s j1) j2)
  obtain ⟨j4, d1, d2, d3⟩ := missrun (c - s.2.1).val (qRun (qRun (qRun s j1) j2) j3)
  refine ⟨j1 ++ j2 ++ j3 ++ j4, ?_, ?_, ?_⟩
  · rw [qRun_append, qRun_append, qRun_append, d1, c1, b1, a1]
    simp only [gen]
    ext <;> simp <;> linarith
  · rw [qRun_append, qRun_append, qRun_append, d2, c2, b2, a2, iterate_val]
    abel
  · rw [qMap_append, qMap_append, qMap_append, qRun_append, qRun_append]
    exact mono_mul _ _ d3 (mono_mul _ _ c3 (mono_mul _ _ b3 a3))

theorem mono_mulVec_ne_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Monomial M) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    M *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0 h1
  funext i
  rcases hM with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · rw [a1, zero_mul, add_zero] at h0
    rw [a2, zero_mul, zero_add] at h1
    fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left a3
    · exact (mul_eq_zero.mp h1).resolve_left a4
  · rw [a1, zero_mul, zero_add] at h0
    rw [a2, zero_mul, add_zero] at h1
    fin_cases i
    · exact (mul_eq_zero.mp h1).resolve_left a4
    · exact (mul_eq_zero.mp h0).resolve_left a3

theorem mono_weight_bound (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Monomial M) :
    ∃ q : ℝ, 0 < q ∧ ∀ v : Fin 2 → ℂ, q * (Complex.normSq (v 0) + Complex.normSq (v 1)) ≤
      Complex.normSq ((M *ᵥ v) 0) + Complex.normSq ((M *ᵥ v) 1) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases hM with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · refine ⟨min (Complex.normSq (M 0 0)) (Complex.normSq (M 1 1)),
      lt_min (Complex.normSq_pos.mpr a3) (Complex.normSq_pos.mpr a4), fun v => ?_⟩
    rw [a1, a2, zero_mul, zero_mul, add_zero, zero_add, Complex.normSq_mul, Complex.normSq_mul]
    have h0 := Complex.normSq_nonneg (v 0)
    have h1 := Complex.normSq_nonneg (v 1)
    have m0 := min_le_left (Complex.normSq (M 0 0)) (Complex.normSq (M 1 1))
    have m1 := min_le_right (Complex.normSq (M 0 0)) (Complex.normSq (M 1 1))
    nlinarith [mul_le_mul_of_nonneg_right m0 h0, mul_le_mul_of_nonneg_right m1 h1]
  · refine ⟨min (Complex.normSq (M 0 1)) (Complex.normSq (M 1 0)),
      lt_min (Complex.normSq_pos.mpr a3) (Complex.normSq_pos.mpr a4), fun v => ?_⟩
    rw [a1, a2, zero_mul, zero_mul, add_zero, zero_add, Complex.normSq_mul, Complex.normSq_mul]
    have h0 := Complex.normSq_nonneg (v 0)
    have h1 := Complex.normSq_nonneg (v 1)
    have m0 := min_le_left (Complex.normSq (M 0 1)) (Complex.normSq (M 1 0))
    have m1 := min_le_right (Complex.normSq (M 0 1)) (Complex.normSq (M 1 0))
    nlinarith [mul_le_mul_of_nonneg_right m0 h1, mul_le_mul_of_nonneg_right m1 h0]

theorem from_every_situation_a_run_of_quarter_words_reaches_every_place_of_its_parity_at_every_context
    (s : Sit) (p : V3) (hp : APFOne.Parity.par p = APFOne.Parity.par s.2.2) (c : Fin 3) :
    ∃ js, (qRun s js).2.2 = p ∧ (qRun s js).2.1 = c ∧ Monomial (qMap s js) ∧
      (∀ v : Fin 2 → ℂ, v ≠ 0 → qMap s js *ᵥ v ≠ 0) ∧
      ∃ q : ℝ, 0 < q ∧ ∀ v : Fin 2 → ℂ, q * (Complex.normSq (v 0) + Complex.normSq (v 1)) ≤
        Complex.normSq ((qMap s js *ᵥ v) 0) + Complex.normSq ((qMap s js *ᵥ v) 1) := by
  obtain ⟨js, h1, h2, h3⟩ := reach s p hp c
  exact ⟨js, h1, h2, h3, mono_mulVec_ne_zero _ h3, mono_weight_bound _ h3⟩

end APFOne.ReachThm

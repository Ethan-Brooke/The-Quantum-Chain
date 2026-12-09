/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_on_the_bridge_every_two_by_two_density_with_gaussian_rational_entries_is_the_matrix_of_a_mixture_of_raw_states_so_the_state_part_of_the_closure_reading_holds
title: On the bridge, every two by two density with Gaussian-rational entries is the matrix of a mixture of raw states, two at most, so with the builder's density of such densities the state part of the closure reading holds for the bridge at every place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 15:54 Pacific: "Proceed" (Amendment F, item 3 of Sib's half:
 saturation under the closure reading; "states need mixtures"). The author, 15:49: "Mixtures of raw states
 only". The builder's rows 104 and 107 (Density, GaussRat, Near, KSaturationClosure, states_dense) and row 112
 (the bridge: Mix, rhoOf, e1, vec, and the representation's four fields). Sib's row 113 (the mixtures lemma).
status: Theorems about the bridge as the builder filed it. The links L and the place p are free; the state
 part does not depend on them, since the bridge's states are the same at every place.
statement: in words.
 1. The raw number e1 is carried to the vector (1, 0), and its weight is one.
 2. For rational a and Gaussian-rational c there is a raw number whose vector is a nonzero real multiple of
    (c, 1 - a).
 3. Every two by two density with Gaussian-rational entries is rhoOf of a mixture of at most two raw states,
    e1 and such a number, with rational weights: the two-pure-state form of row 113 read on the bridge's names.
 4. So, by states_dense, every two by two density is approached entry by entry, as closely as one likes, by
    rhoOf of some mixture of raw states.
 5. So for the links L and the place p, there is a sound representation of the bridge on a carrier of rank two
    whose state clause of the closure reading holds.
note: Only the state clause of KSaturationClosure is typed. The effect clause and the measurement clause are
 not; the effect clause is open (evidence only, filed 15:40). No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_two_by_two_density_is_a_mixture_of_at_most_two_pure_states_from_vectors_read_off_its_entries_with_a_rational_weight_where_its_entries_are_gaussian_rational
import Theorems.Thm_APFTarget_the_literal_saturation_K_gives_the_gaussian_rational_reading_which_gives_the_closure_reading_and_a_fragment_of_one_state_and_one_effect_fails_the_closure_reading
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Theorems.Thm_APFBridge_one_way_at_a_place_through_any_links_meets_Paper_5s_sound_target_items_i_to_iv_on_a_carrier_of_rank_two_and_one_rank_serves_every_place
set_option autoImplicit false
open APFTarget APFPaper6.TurnRule3

namespace APFSib.StatePart

theorem vec_e1 : APFBridge.vec APFBridge.e1 = ![1, 0] := by
  funext i
  fin_cases i
  · exact Complex.ext (by simp [APFBridge.vec, APFBridge.cpart, APFBridge.e1])
      (by simp [APFBridge.vec, APFBridge.cpart, APFBridge.e1])
  · exact Complex.ext (by simp [APFBridge.vec, APFBridge.cpart, APFBridge.e1])
      (by simp [APFBridge.vec, APFBridge.cpart, APFBridge.e1])

theorem weight_e1 : weight APFBridge.e1 = 1 := rfl

theorem vec_num (q : Num4) : APFBridge.vec q = ![⟨(q.r : ℝ), (q.x : ℝ)⟩, ⟨(q.y : ℝ), (q.z : ℝ)⟩] := by
  funext i
  fin_cases i <;> rfl

/-- The mixture of the first pure state alone. -/
theorem rhoOf_first (h : (∀ i : Fin 1, 0 ≤ ((![((1 : ℚ), APFBridge.e1)] : Fin 1 → ℚ × Num4) i).1 ∧
      weight ((![((1 : ℚ), APFBridge.e1)] : Fin 1 → ℚ × Num4) i).2 ≠ 0) ∧
      ∑ i, ((![((1 : ℚ), APFBridge.e1)] : Fin 1 → ℚ × Num4) i).1 = 1) :
    APFBridge.rhoOf ⟨1, ⟨![((1 : ℚ), APFBridge.e1)], h⟩⟩ =
      Matrix.of (fun i j => (![1, 0] : Fin 2 → ℂ) i * star ((![1, 0] : Fin 2 → ℂ) j)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [APFBridge.rhoOf, APFBridge.ket, vec_e1, weight_e1]

/-- A number whose two parts are a given whole multiple of (c, 1 - a), for rational a, c's parts. -/
theorem a_number_along (p cr ci : ℚ) :
    ∃ (W : Num4) (M : ℝ), M ≠ 0 ∧ (W.r : ℝ) = M * cr ∧ (W.x : ℝ) = M * ci ∧ (W.y : ℝ) = M * (1 - p) ∧ W.z = 0 := by
  refine ⟨⟨cr.num * ci.den * p.den, ci.num * cr.den * p.den, ((p.den : ℤ) - p.num) * cr.den * ci.den, 0⟩,
    (cr.den : ℝ) * ci.den * p.den, by positivity, ?_, ?_, ?_, rfl⟩
  · push_cast
    rw [Rat.cast_def cr]
    field_simp
  · push_cast
    rw [Rat.cast_def ci]
    field_simp
  · push_cast
    rw [Rat.cast_def p]
    field_simp

/-- Every two by two density with Gaussian-rational entries is the matrix of a mixture of raw states. -/
theorem every_gaussian_rational_density_is_the_matrix_of_a_mixture (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : Density ρ) (hq : GaussRat ρ) : ∃ s : APFBridge.Mix, APFBridge.rhoOf s = ρ := by
  obtain ⟨him, h11, h10⟩ := APFSib.Mixtures.entries_of_a_two_by_two_density ρ hρ
  have hcb := APFSib.Mixtures.corner_bound ρ hρ
  by_cases ha : (ρ 0 0).re = 1
  · refine ⟨⟨1, ⟨![((1 : ℚ), APFBridge.e1)], ⟨fun i => ?_, by simp⟩⟩⟩, ?_⟩
    · fin_cases i
      exact ⟨by norm_num, by simp [weight_e1]⟩
    · rw [rhoOf_first]
      exact (APFSib.Mixtures.where_the_first_corner_is_one_it_is_the_first_pure_state ρ hρ ha).symm
  · obtain ⟨p, _, hp, _⟩ := hq 0 0
    obtain ⟨cr, ci, hcr, hci⟩ := hq 0 1
    have hp1 : (p : ℝ) ≠ 1 := by rw [← hp]; exact ha
    have hpq : p ≠ 1 := fun h => hp1 (by rw [h]; norm_num)
    have hns : Complex.normSq (ρ 0 1) = (cr : ℝ) ^ 2 + (ci : ℝ) ^ 2 := by
      rw [Complex.normSq_apply, hcr, hci]; ring
    rw [hns, hp] at hcb
    have hle : (p : ℝ) < 1 := by
      rcases lt_or_gt_of_ne hp1 with h | h
      · exact h
      · nlinarith [sq_nonneg (cr : ℝ), sq_nonneg (ci : ℝ)]
    have hpos : (0 : ℝ) < 1 - p := by linarith
    obtain ⟨W, M, hM, hWr, hWx, hWy, hWz⟩ := a_number_along p cr ci
    set lam : ℚ := p - (cr ^ 2 + ci ^ 2) / (1 - p) with hlam
    have hlamR : (lam : ℝ) = p - ((cr : ℝ) ^ 2 + (ci : ℝ) ^ 2) / (1 - p) := by
      rw [hlam]; push_cast; ring
    have hlam0 : (0 : ℝ) ≤ lam := by
      rw [hlamR, sub_nonneg, div_le_iff₀ hpos]; linarith
    have hlam1 : (lam : ℝ) ≤ 1 := by
      rw [hlamR]
      have : (0 : ℝ) ≤ ((cr : ℝ) ^ 2 + (ci : ℝ) ^ 2) / (1 - p) := div_nonneg (by positivity) hpos.le
      linarith
    have hS : (0 : ℝ) < (cr : ℝ) ^ 2 + (ci : ℝ) ^ 2 + (1 - p) ^ 2 := by positivity
    have hwW : (weight W : ℝ) = M ^ 2 * ((cr : ℝ) ^ 2 + (ci : ℝ) ^ 2 + (1 - p) ^ 2) := by
      simp only [weight]; push_cast; rw [hWr, hWx, hWy, hWz]; push_cast; ring
    have hW0 : weight W ≠ 0 := by
      intro h
      have : (weight W : ℝ) = 0 := by exact_mod_cast h
      rw [hwW] at this
      have : M ^ 2 * ((cr : ℝ) ^ 2 + (ci : ℝ) ^ 2 + (1 - p) ^ 2) ≠ 0 := by positivity
      contradiction
    refine ⟨⟨2, ⟨![(lam, APFBridge.e1), (1 - lam, W)], ⟨fun i => ?_, by simp⟩⟩⟩, ?_⟩
    · fin_cases i
      · exact ⟨by exact_mod_cast hlam0, by simp [weight_e1]⟩
      · refine ⟨?_, hW0⟩
        have : ((1 - lam : ℚ) : ℝ) ≥ 0 := by push_cast; linarith
        exact_mod_cast this
    · set c : ℂ := ⟨(cr : ℝ), (ci : ℝ)⟩ with hc
      have e00 : ρ 0 0 = ((p : ℝ) : ℂ) := Complex.ext (by simp [hp]) (by simp [him])
      have e01 : ρ 0 1 = c := Complex.ext hcr hci
      have hK : c * star c = (((cr : ℝ) ^ 2 + (ci : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_mk]; push_cast; ring
      have hvW : APFBridge.vec W = ![(M : ℂ) * c, (M : ℂ) * (1 - ((p : ℝ) : ℂ))] := by
        rw [vec_num]
        funext k
        fin_cases k
        · exact Complex.ext (by simp [hWr, hc]) (by simp [hWx, hc])
        · exact Complex.ext (by simp [hWy]) (by simp [hWz])
      have hwC : ((weight W : ℝ) : ℂ) = (M : ℂ) ^ 2 * (c * star c + (1 - ((p : ℝ) : ℂ)) ^ 2) := by
        rw [hwW, hK]; push_cast; ring
      have hlC : (((lam : ℚ) : ℝ) : ℂ) = ((p : ℝ) : ℂ) - c * star c / (1 - ((p : ℝ) : ℂ)) := by
        rw [hlamR, hK]; push_cast; ring
      have hl1C : (((1 - lam : ℚ) : ℝ) : ℂ) = 1 - (((lam : ℚ) : ℝ) : ℂ) := by push_cast; ring
      have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM
      have h1p : (1 - ((p : ℝ) : ℂ)) ≠ 0 := by
        intro h; apply hp1; have := congrArg Complex.re h; simp at this; linarith
      have hSC : c * star c + (1 - ((p : ℝ) : ℂ)) ^ 2 ≠ 0 := by
        rw [hK]
        have : (((cr : ℝ) ^ 2 + (ci : ℝ) ^ 2 : ℝ) : ℂ) + (1 - ((p : ℝ) : ℂ)) ^ 2 =
            ((((cr : ℝ) ^ 2 + (ci : ℝ) ^ 2 + (1 - p) ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact_mod_cast hS.ne'
      have hSC' : c * (starRingEnd ℂ) c + (1 - ((p : ℝ) : ℂ)) ^ 2 ≠ 0 := hSC
      funext i j
      simp only [APFBridge.rhoOf, Fin.sum_univ_two, APFBridge.ket, Matrix.cons_val_zero, Matrix.cons_val_one,
        vec_e1, weight_e1, hvW]
      rw [Complex.ofReal_div, Complex.ofReal_div, hl1C, hwC, hlC]
      simp only [Int.cast_one, Complex.ofReal_one, div_one, Complex.star_def]
      fin_cases i <;> fin_cases j
      · show _ = ρ 0 0
        rw [e00]
        simp only [Fin.zero_eta, Matrix.cons_val_zero]
        simp only [map_one, map_mul, Complex.conj_ofReal]
        field_simp
        ring
      · show _ = ρ 0 1
        rw [e01]
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [map_one, map_zero, map_mul, map_sub, Complex.conj_ofReal]
        field_simp
        ring
      · show _ = ρ 1 0
        rw [h10, e01, Complex.star_def]
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [map_one, map_mul, Complex.conj_ofReal]
        field_simp
        ring
      · show _ = ρ 1 1
        rw [h11, e00]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_one, map_zero,
          map_mul, map_sub, Complex.conj_ofReal]
        field_simp
        ring

/-- So every two by two density is approached, entry by entry, by the matrix of a mixture of raw states. -/
theorem every_density_is_approached_by_the_matrix_of_a_mixture (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : Density ρ) (ε : ℝ) (hε : 0 < ε) : ∃ s : APFBridge.Mix, Near ε (APFBridge.rhoOf s) ρ := by
  obtain ⟨ρ', hd, hg, hn⟩ := states_dense ρ hρ ε hε
  obtain ⟨s, hs⟩ := every_gaussian_rational_density_is_the_matrix_of_a_mixture ρ' hd hg
  exact ⟨s, hs ▸ hn⟩

/-- So at every place, through any links, the bridge has a sound representation of rank two whose state
clause of the closure reading holds. -/
theorem the_state_part_of_the_closure_reading_holds_for_the_bridge_at_every_place
    (L : APFOne.Quarter.LinksQ) (p : V3) :
    ∃ R : SoundRep (APFBridge.bridge L p), R.n = 2 ∧
      ∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, Density ρ → ∀ ε : ℝ, 0 < ε → ∃ s, Near ε (R.ρ s) ρ :=
  ⟨{ n := 2
     ρ := APFBridge.rhoOf
     e := APFBridge.effOf L p
     effects_pos := APFBridge.effects_pos L p
     states_density := APFBridge.states_density
     meas_sum := fun m => APFBridge.meas_sum L p m
     weight_trace := fun s x => APFBridge.weight_trace L p s x }, rfl,
   fun ρ hρ ε hε => every_density_is_approached_by_the_matrix_of_a_mixture ρ hρ ε hε⟩

end APFSib.StatePart

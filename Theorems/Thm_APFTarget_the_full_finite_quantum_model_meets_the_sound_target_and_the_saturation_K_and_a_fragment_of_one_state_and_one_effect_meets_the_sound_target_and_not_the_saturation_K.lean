/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFTarget_the_full_finite_quantum_model_meets_the_sound_target_and_the_saturation_K_and_a_fragment_of_one_state_and_one_effect_meets_the_sound_target_and_not_the_saturation_K
title: The far end's definitions are not empty and the saturation K is more than the sound target: the full finite quantum model of every rank meets the sound target and KSaturation, and the fragment of one state and one effect meets the sound target at rank one and fails KSaturation
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 11:57 Pacific: "Do the housekeeping, then start the far end: the
 target theorem with Paper 5's four saturation conditions as named Ks". Paper 5 Supplement v7.33, the soundness
 theorem and its strong saturation form. This seat's Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs.
status: Theorems about the target's definitions only. No world of APF is used.
statement: in words.
 1. The full finite quantum model of every rank meets the sound target.
 2. Its representation meets KSaturation.
 3. The fragment with one state, one effect and no measurement, the weight one, meets the sound target at rank one.
 4. That representation fails KSaturation: the positive contraction nought is no effect of it.
 SO, in words: the target's definitions can be met, and KSaturation says more than items (i) to (iv).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. This rules nothing.
-/
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
namespace APFTarget

/-- 1. The full finite quantum model of every rank meets the sound target. -/
theorem the_full_model_meets_the_sound_target (n : ℕ) : SoundTarget (fullModel n) :=
  ⟨{ n := n
     ρ := fun s => s.1
     e := fun x => x.1
     effects_pos := fun x => x.2
     states_density := fun s => s.2
     meas_sum := fun m => m.2.2.2
     weight_trace := fun _ _ => rfl }⟩

/-- 2. Its representation meets KSaturation. -/
theorem the_full_model_meets_the_saturation_K (n : ℕ) :
    ∃ R : SoundRep (fullModel n), R.n = n ∧ KSaturation R := by
  refine ⟨{ n := n
            ρ := fun s => s.1
            e := fun x => x.1
            effects_pos := fun x => x.2
            states_density := fun s => s.2
            meas_sum := fun m => m.2.2.2
            weight_trace := fun _ _ => rfl }, rfl, ?_, ?_, ?_⟩
  · intro E hE
    exact ⟨⟨E, hE⟩, rfl⟩
  · intro ρ hρ
    exact ⟨⟨ρ, hρ⟩, rfl⟩
  · intro k Es hE hs
    exact ⟨⟨k, Es, hE, hs⟩, Equiv.refl _, fun _ => rfl⟩

theorem pos_zero_one : Pos (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨fun i j => by simp, fun v => by simp⟩

theorem pos_one_one : Pos (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one, Complex.mul_re]
    show 0 ≤ (star (v 0)).re * (v 0).re - (star (v 0)).im * (v 0).im
    rw [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- 3. The fragment of one state and one effect meets the sound target at rank one. -/
theorem one_state_and_one_effect_meets_the_sound_target :
    SoundTarget ⟨Unit, Unit, Empty, fun _ => Empty, fun _ => inferInstance, fun m => Empty.elim m,
      fun _ _ => 1⟩ :=
  ⟨{ n := 1
     ρ := fun _ => 1
     e := fun _ => 1
     effects_pos := fun _ => ⟨pos_one_one, by rw [sub_self]; exact pos_zero_one⟩
     states_density := fun _ => ⟨pos_one_one, by simp [tr]⟩
     meas_sum := fun m => Empty.elim m
     weight_trace := fun _ _ => by simp [tr] }⟩

/-- 4. That representation fails KSaturation: the positive contraction nought is no effect of it. -/
theorem one_state_and_one_effect_fails_the_saturation_K :
    ¬ KSaturation (F := ⟨Unit, Unit, Empty, fun _ => Empty, fun _ => inferInstance, fun m => Empty.elim m,
      fun _ _ => 1⟩)
      { n := 1
        ρ := fun _ => 1
        e := fun _ => 1
        effects_pos := fun _ => ⟨pos_one_one, by rw [sub_self]; exact pos_zero_one⟩
        states_density := fun _ => ⟨pos_one_one, by simp [tr]⟩
        meas_sum := fun m => Empty.elim m
        weight_trace := fun _ _ => by simp [tr] } := by
  rintro ⟨hE, -, -⟩
  obtain ⟨x, hx⟩ := hE 0 ⟨pos_zero_one, by rw [sub_zero]; exact pos_one_one⟩
  have h := congrFun (congrFun hx 0) 0
  simp at h

end APFTarget

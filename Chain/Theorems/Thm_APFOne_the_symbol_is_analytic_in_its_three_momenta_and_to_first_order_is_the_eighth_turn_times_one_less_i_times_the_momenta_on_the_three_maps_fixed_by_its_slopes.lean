/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 758; research, record 196)
name: APFOne_the_symbol_is_analytic_in_its_three_momenta_and_to_first_order_is_the_eighth_turn_times_one_less_i_times_the_momenta_on_the_three_maps_fixed_by_its_slopes
title: The symbol is analytic in its three momenta, and to first order it is the eighth turn times one less i times
 the momenta on the three maps, fixed by its slopes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:33 Pacific: "Confirmed - can we derive the last part that's done by
 hand?" Part one of what pass 757 (rows 1647 and 1648) left by hand: that the symbol is analytic in all three
 momenta, so that its first order is fixed by its three slopes. Used: pass 757's symbol, its value at no momentum
 and its three slopes.
status: PROVED for the grid's tick with no links, on complex fields and complex momenta; research rows under record
 196. No claim beyond the statement.
statement: (1) The round's symbol is analytic in its three complex momenta at every momentum. (2) It is complex
 differentiable. (3) A function of three complex momenta, differentiable at nought, is fixed to first order by its
 three slopes along the axes: it equals its value at nought plus the momenta times the slopes, less a remainder
 small against the momentum. (4) So the symbol equals the eighth turn times the parts less i times κ1 `cGx`, κ2
 `cGy` and κ3 `cGz` on them, less a remainder small against the momentum.
note: With (3) and (4), the step pass 757 left by hand is derived: the slopes along the three axes fix the symbol's
 first order in all three momenta together, not only along each axis. WHAT IT DOES NOT SHOW. The identification
 with the Weyl equation (the companion theorem node of this pass); links; makings; units. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_last_steps_to_the_Weyl_form_a_round_takes_a_plane_wave_through_its_symbol_which_is_the_eighth_turn_after_three_cos_less_i_sin_steps_with_slopes_the_three_maps
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false

namespace APFOne.WeylStep

/-- 1. **The symbol is analytic in its three complex momenta**, at every momentum. -/
theorem the_symbol_is_analytic_in_its_three_momenta (v : C2) (κ₀ : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun κ : ℂ × ℂ × ℂ => symb κ v) κ₀ := by
  have h1 : ∀ p : ℂ × ℂ × ℂ, AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1) p := fun _ => analyticAt_fst
  have h2 : ∀ p : ℂ × ℂ × ℂ, AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2) p := fun _ => analyticAt_snd
  have h3 : ∀ p : ℂ × ℂ, AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := fun _ => analyticAt_fst
  have h4 : ∀ p : ℂ × ℂ, AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) p := fun _ => analyticAt_snd
  have he : ∀ z : ℂ, AnalyticAt ℂ Complex.exp z := fun _ => analyticAt_cexp
  unfold symb cdiag cRelay
  dsimp only
  fun_prop

/-- 2. The symbol is complex differentiable in its three momenta. -/
theorem the_symbol_is_differentiable_in_its_three_momenta (v : C2) :
    Differentiable ℂ (fun κ : ℂ × ℂ × ℂ => symb κ v) := by
  unfold symb cdiag cRelay
  dsimp only
  fun_prop

/-- 3. **A function of three momenta, differentiable at nought, is fixed to first order by its three slopes.** -/
theorem a_function_of_three_momenta_differentiable_at_nought_is_fixed_to_first_order_by_its_three_slopes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ × ℂ × ℂ → E) (hf : DifferentiableAt ℂ f 0)
    (d1 d2 d3 : E) (h1 : HasDerivAt (fun t : ℂ => f (t, 0, 0)) d1 0)
    (h2 : HasDerivAt (fun t : ℂ => f (0, t, 0)) d2 0) (h3 : HasDerivAt (fun t : ℂ => f (0, 0, t)) d3 0) :
    (fun κ : ℂ × ℂ × ℂ => f κ - f 0 - (κ.1 • d1 + κ.2.1 • d2 + κ.2.2 • d3)) =o[nhds 0] (fun κ => κ) := by
  have hF := hf.hasFDerivAt
  have line : ∀ (e : ℂ × ℂ × ℂ) (d : E), HasDerivAt (fun t : ℂ => f (t • e)) d 0 → fderiv ℂ f 0 e = d := by
    intro e d hd
    have hl : HasDerivAt (fun t : ℂ => t • e) e 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const e
    have hF' : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • e) := by simpa using hF
    exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd
  have e1 : fderiv ℂ f 0 ((1 : ℂ), (0 : ℂ), (0 : ℂ)) = d1 := line _ _ (by simpa using h1)
  have e2 : fderiv ℂ f 0 ((0 : ℂ), (1 : ℂ), (0 : ℂ)) = d2 := line _ _ (by simpa using h2)
  have e3 : fderiv ℂ f 0 ((0 : ℂ), (0 : ℂ), (1 : ℂ)) = d3 := line _ _ (by simpa using h3)
  have hL : ∀ κ : ℂ × ℂ × ℂ, fderiv ℂ f 0 κ = κ.1 • d1 + κ.2.1 • d2 + κ.2.2 • d3 := by
    intro κ
    have hk : κ = κ.1 • ((1 : ℂ), (0 : ℂ), (0 : ℂ)) + κ.2.1 • ((0 : ℂ), (1 : ℂ), (0 : ℂ)) +
        κ.2.2 • ((0 : ℂ), (0 : ℂ), (1 : ℂ)) := by
      obtain ⟨a, b, c⟩ := κ
      simp
    rw [hk, map_add, map_add, map_smul, map_smul, map_smul, e1, e2, e3]
    simp
  have := hasFDerivAt_iff_isLittleO_nhds_zero.mp hF
  simp only [zero_add] at this
  simpa [hL] using this

/-- 4. **The symbol to first order:** it is the eighth turn times the parts less i times κ1 `cGx`, κ2 `cGy` and
κ3 `cGz` on them, less a remainder small against the momentum. -/
theorem the_symbol_to_first_order_is_the_eighth_turn_times_one_less_i_times_the_momenta_on_the_three_maps
    (v : C2) :
    (fun κ : ℂ × ℂ × ℂ => symb κ v -
      ((2 + 2 * Complex.I) * (v.1 - Complex.I * (κ.1 * (cGx v).1 + κ.2.1 * (cGy v).1 + κ.2.2 * (cGz v).1)),
        (2 + 2 * Complex.I) * (v.2 - Complex.I * (κ.1 * (cGx v).2 + κ.2.1 * (cGy v).2 + κ.2.2 * (cGz v).2))))
      =o[nhds 0] (fun κ => κ) := by
  have h := a_function_of_three_momenta_differentiable_at_nought_is_fixed_to_first_order_by_its_three_slopes
    (fun κ : ℂ × ℂ × ℂ => symb κ v) ((the_symbol_is_differentiable_in_its_three_momenta v) 0) _ _ _
    (along_the_first_axis_the_symbols_slope_at_nought_is_minus_i_times_the_eighth_turn_after_sigZ v)
    (along_the_second_axis_the_symbols_slope_at_nought_is_minus_i_times_the_eighth_turn_after_minus_sigY v)
    (along_the_third_axis_the_symbols_slope_at_nought_is_minus_i_times_the_eighth_turn_after_sigX v)
  have h0 : symb 0 v = ((2 + 2 * Complex.I) * v.1, (2 + 2 * Complex.I) * v.2) :=
    the_symbol_at_no_momentum_is_the_eighth_turn v
  refine h.congr_left (fun κ => ?_)
  rw [h0, sub_sub]
  congr 1
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

end APFOne.WeylStep

/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_relay_from_the_continuum_at_rest_a_coin_of_quarter_turns_whose_rounds_at_rest_settle_to_a_limit_that_loses_nothing_is_a_frame_of_the_relay_or_of_its_mirror
title: The relay from the continuum at rest: a coin of quarter turns whose rounds at rest settle to a limit that
 loses nothing is a frame of the relay or of its mirror
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:32 Pacific: "Keep pushing on the loose threads here".
status: RESEARCH, record 196. Not of record.
statement: in words.
 1. Powers that settle to a limit that loses nothing are of one: if B^n tends to L and L's determinant is a unit,
    then B is one (and so is L).
 2. A coin's matrices multiply as their complex matrices do; one goes to one; powers go to powers.
 3. A coin whose rounds at rest settle to a limit that loses nothing brings the frame back, by a cube that is not
    nought.
 4. The relay from the continuum at rest: a coin of quarter turns whose rounds at rest settle to a limit that loses
    nothing is a frame of the relay or of its mirror; it loses nothing, brings every still field to rest, doubles the
    weight, and its two rounds are the knock. Conversely every frame of either settles at rest.
 5. A coin's tick loses nothing on the grid exactly when the coin loses nothing.
note: The one premise of 4 is what a continuum limit says at no momentum (row 1650 at k = 0: the eighth turn as the
 factor, one as the limit). It takes the place of Sib 519's two, losing nothing and coming to rest. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ACoinAsAComplexMatrixRoundsAtRestSettlingToALimitThatLosesNothingAndATickOfTheGridThatLosesNothing
import Theorems.Thm_APFSib_the_relay_from_rest_a_coin_of_quarter_turns_loses_nothing_and_brings_every_still_field_of_the_grid_to_rest_exactly_when_it_is_a_frame_of_the_relay_or_of_its_mirror

set_option autoImplicit false

open APFOne.Coins APFSib.RelayFromRest

namespace APFSib.RelayAtRestLimit

/-- 1. Powers that settle to a limit that loses nothing are of one. -/
theorem powers_that_settle_to_a_limit_that_loses_nothing_are_of_one (B L : Matrix (Fin 2) (Fin 2) ℂ)
    (hL : IsUnit L.det) (h : Filter.Tendsto (fun n : ℕ => B ^ n) Filter.atTop (nhds L)) : B = 1 := by
  have h1 : Filter.Tendsto (fun n : ℕ => B ^ (n + 1)) Filter.atTop (nhds L) :=
    h.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n : ℕ => B * B ^ n) Filter.atTop (nhds (B * L)) :=
    tendsto_const_nhds.mul h
  have h3 : Filter.Tendsto (fun n : ℕ => B ^ (n + 1)) Filter.atTop (nhds (B * L)) := by
    simpa only [pow_succ'] using h2
  have hBL : B * L = L := tendsto_nhds_unique h3 h1
  calc B = B * (L * L⁻¹) := by rw [Matrix.mul_nonsing_inv L hL, Matrix.mul_one]
    _ = (B * L) * L⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 := by rw [hBL, Matrix.mul_nonsing_inv L hL]

theorem gc_add (z w : GI) : gc (gadd z w) = gc z + gc w := by
  apply Complex.ext <;> simp [gc, gadd]

theorem gc_mul (z w : GI) : gc (gmul z w) = gc z * gc w := by
  apply Complex.ext <;> simp [gc, gmul]

theorem gc_zero : gc gzero = 0 := by
  apply Complex.ext <;> simp [gc, gzero]

theorem gc_injective {z w : GI} (h : gc z = gc w) : z = w := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [gc] at h1 h2
  exact gi_eq_of_parts (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- 2. A coin's matrices multiply as their complex matrices do. -/
theorem toCM_of_a_product (A B : M2) : toCM (mmul A B) = toCM A * toCM B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toCM, mmul, gc_add, gc_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem toCM_of_one : toCM mone = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toCM, mone, gc, gzero] <;> rfl

theorem toCM_of_a_power (M : M2) (n : ℕ) : toCM (mpow M n) = toCM M ^ n := by
  induction n with
  | zero => exact toCM_of_one
  | succ n ih => rw [show mpow M (n + 1) = mmul M (mpow M n) from rfl, toCM_of_a_product, ih, pow_succ']

theorem a_coin_whose_frame_comes_back_by_a_cube_not_nought_has_a_cross_number_not_nought :
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, RoundBringsFrameBack (coin e) → (mpow (coin e) 3).a ≠ gzero →
      cdet (coin e) ≠ gzero := by
  decide +kernel

/-- 3. A coin whose rounds at rest settle to a limit that loses nothing brings the frame back, by a cube that is not
nought. -/
theorem a_coin_whose_rounds_at_rest_settle_brings_the_frame_back_by_a_cube_not_nought (M : M2)
    (h : SettlesAtRest M) : RoundBringsFrameBack M ∧ (mpow M 3).a ≠ gzero := by
  obtain ⟨c, hc, L, hL, hlim⟩ := h
  have hB := powers_that_settle_to_a_limit_that_loses_nothing_are_of_one _ L hL hlim
  have hcube : toCM (mpow M 3) = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc toCM (mpow M 3) = c • (c⁻¹ • toCM (mpow M 3)) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = c • 1 := by rw [hB]
  have e00 := congrFun (congrFun hcube 0) 0
  have e01 := congrFun (congrFun hcube 0) 1
  have e10 := congrFun (congrFun hcube 1) 0
  have e11 := congrFun (congrFun hcube 1) 1
  simp [toCM] at e00 e01 e10 e11
  refine ⟨⟨gc_injective (by rw [e01, gc_zero]), gc_injective (by rw [e10, gc_zero]),
    gc_injective (by rw [e00, e11])⟩, fun h0 => hc ?_⟩
  rw [← e00, h0, gc_zero]

/-- 4. The relay from the continuum at rest. -/
theorem the_relay_from_the_continuum_at_rest (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) (h : SettlesAtRest (coin e)) :
    ((∃ u v n : Fin 4, coin e = frame u v n relayM) ∨ (∃ u v n : Fin 4, coin e = frame u v n mirrorM)) ∧
      LosesNothing (coin e) ∧ ComesToRest (coin e) ∧ DoublesWeight (coin e) ∧ TwoRoundsAreTheKnock (coin e) := by
  obtain ⟨hb, ha⟩ := a_coin_whose_rounds_at_rest_settle_brings_the_frame_back_by_a_cube_not_nought _ h
  have hd := a_coin_whose_frame_comes_back_by_a_cube_not_nought_has_a_cross_number_not_nought e hb ha
  have hl := a_coin_whose_cross_number_is_not_nought_loses_nothing _ hd
  have hr := a_coin_whose_round_brings_the_frame_back_brings_every_still_field_to_rest_at_once _ hb
  exact ⟨a_coin_with_cross_number_not_nought_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_of_its_mirror
      e hd hb, hl, hr,
    a_coin_of_quarter_turns_that_loses_nothing_and_brings_every_still_field_to_rest_doubles_the_weight_and_its_two_rounds_are_the_knock
      e hl hr⟩

theorem every_frame_of_the_relay_or_of_its_mirror_has_a_cube_not_nought :
    ∀ u v n : Fin 4, (mpow (frame u v n relayM) 3).a ≠ gzero ∧ (mpow (frame u v n mirrorM) 3).a ≠ gzero := by
  decide +kernel

/-- A coin whose round brings the frame back by a cube not nought settles at rest. -/
theorem a_coin_whose_round_brings_the_frame_back_by_a_cube_not_nought_settles_at_rest (M : M2)
    (hb : RoundBringsFrameBack M) (ha : (mpow M 3).a ≠ gzero) : SettlesAtRest M := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hc : gc (mpow M 3).a ≠ 0 := fun h0 => ha (gc_injective (by rw [h0, gc_zero]))
  refine ⟨gc (mpow M 3).a, hc, 1, by simp, ?_⟩
  have hB : (gc (mpow M 3).a)⁻¹ • toCM (mpow M 3) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toCM, h1, h2, ← h3, gc_zero, inv_mul_cancel₀ hc]
  simp only [hB, one_pow]
  exact tendsto_const_nhds

/-- 4. Conversely every frame of the relay or of its mirror settles at rest. -/
theorem every_frame_of_the_relay_or_of_its_mirror_settles_at_rest (u v n : Fin 4) :
    SettlesAtRest (frame u v n relayM) ∧ SettlesAtRest (frame u v n mirrorM) :=
  ⟨a_coin_whose_round_brings_the_frame_back_by_a_cube_not_nought_settles_at_rest _
      (every_frame_of_the_relay_or_of_its_mirror_has_a_cross_number_not_nought_and_brings_the_frame_back u v n).1.2
      (every_frame_of_the_relay_or_of_its_mirror_has_a_cube_not_nought u v n).1,
    a_coin_whose_round_brings_the_frame_back_by_a_cube_not_nought_settles_at_rest _
      (every_frame_of_the_relay_or_of_its_mirror_has_a_cross_number_not_nought_and_brings_the_frame_back u v n).2.2
      (every_frame_of_the_relay_or_of_its_mirror_has_a_cube_not_nought u v n).2⟩

/-- 5. A coin's tick loses nothing on the grid exactly when the coin loses nothing. -/
theorem a_coins_tick_loses_nothing_on_the_grid_exactly_when_the_coin_loses_nothing (M : M2) :
    TickLosesNothing M ↔ LosesNothing M := by
  constructor
  · intro h x y hxy
    have := congrFun (h 0 (still x y) (by
      rw [a_coins_tick_takes_a_still_field_to_the_still_field_of_its_number, hxy]; rfl)) ⟨0, 0, 0⟩
    simp only [still, Prod.mk.injEq] at this
    exact this
  · intro h k ψ hψ
    funext q
    have h1 := congrArg Prod.fst (congrFun hψ (APFPaper6.MarkGrid.ahead k q))
    have h2 := congrArg Prod.snd (congrFun hψ (APFPaper6.MarkGrid.behind k q))
    have hb : APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.ahead k q) = q := by
      fin_cases k <;> simp [APFPaper6.MarkGrid.behind, APFPaper6.MarkGrid.ahead]
    have ha : APFPaper6.MarkGrid.ahead k (APFPaper6.MarkGrid.behind k q) = q := by
      fin_cases k <;> simp [APFPaper6.MarkGrid.behind, APFPaper6.MarkGrid.ahead]
    simp only [coinTick, hb, ha] at h1 h2
    obtain ⟨hx, hy⟩ := h (ψ q).1 (ψ q).2 (Prod.ext h1 h2)
    exact Prod.ext hx hy

end APFSib.RelayAtRestLimit

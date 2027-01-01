/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatARunMustKeep

/-!
**A strip that is left alone.** The third of three strips is stepped twice and then left alone. The other two pass through one of two runs, each with four steps and two exchanges. The final configurations agree, and so do the moments of the third strip (`left_alone`). The squared amplitudes are 4, 4, 4 in the one run and 8, 0, 4 in the other (`amounts`).

By the squares the third strip has the share 1/3 in both (`by_squares`). By their second power, the fourth power of the modulus, it has the shares 1/3 and 1/5, although nothing was done to it (`by_fourth_powers`). Under the condition of `TheOtherStrips.lean` it is found with the frequency 1/3 in both (`one_third`).
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.Keep
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Traces.OneForThree
variable {W : Often.World}

def start : Page 3 := ![(false, false), (false, false), (false, true)]
abbrev x01 : Op 3 := .swap (Equiv.swap 0 1)
def ready : List (Op 3) := [.step 2, .step 2]
def split : List (Op 3) := ready ++ [.step 1, x01, x01, .step 1, .step 1, .step 1]
def focus : List (Op 3) := ready ++ [.step 0, x01, .step 1, .step 1, x01, .step 0]

/-- the final configurations agree, and so do the moments of the third strip -/
theorem left_alone : last split start = last focus start ∧ moments split start 2 = moments focus start 2 := by decide

theorem amounts : (∀ a, sq (moments split start a) = 4) ∧ (sq (moments focus start 0) = 8 ∧ sq (moments focus start 1) = 0 ∧ sq (moments focus start 2) = 4) := by decide

/-- the share by the power `p` of the squared modulus -/
noncomputable def byPower (p : ℕ) (x : Runs 3) (c : Fin 3) : ℝ := (sq (x c) : ℝ) ^ p / ∑ a, (sq (x a) : ℝ) ^ p

theorem by_squares : shares (moments split start) 2 = 1 / 3 ∧ shares (moments focus start) 2 = 1 / 3 := by
  constructor
  · simp only [shares, normSq_is, amounts.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · simp only [shares, normSq_is, Fin.sum_univ_three, amounts.2.1, amounts.2.2.1, amounts.2.2.2]; norm_num

theorem by_fourth_powers : byPower 2 (moments split start) 2 = 1 / 3 ∧ byPower 2 (moments focus start) 2 = 1 / 5 := by
  constructor
  · simp only [byPower, amounts.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · simp only [byPower, Fin.sum_univ_three, amounts.2.1, amounts.2.2.1, amounts.2.2.2]; norm_num

theorem live : NotAll (moments split start) ∧ NotAll (moments focus start) :=
  ⟨(notAll_iff _).2 ⟨2, by rw [amounts.1]; norm_num⟩, (notAll_iff _).2 ⟨2, by rw [amounts.2.2.2]; norm_num⟩⟩

/-- **The strip that is left alone is found equally often,** under the condition of `TheOtherStrips.lean`. -/
theorem one_third (one : OneThing W) :
    Tendsto (Often.part (W.found _ live.1) 2) atTop (𝓝 (1 / 3)) ∧ Tendsto (Often.part (W.found _ live.2) 2) atTop (𝓝 (1 / 3)) := by
  have a := one_thing_iff_born.mp one _ live.1 2
  have b := one_thing_iff_born.mp one _ live.2 2
  rw [by_squares.1] at a
  rw [by_squares.2] at b
  exact ⟨a, b⟩

/-- **The same for every power.** Two amplitudes give the same shares at all strips by the power `p` if and only if they do so by the squares. What must be known of a run is therefore the same for every power. -/
theorem same_for_every_power {n p : ℕ} (hp : p ≠ 0) {a b : Fin n → ℝ} (ha : ∀ c, 0 ≤ a c) (hb : ∀ c, 0 ≤ b c) (sa : 0 < ∑ c, a c) (sb : 0 < ∑ c, b c) :
    (∀ c, a c ^ p / ∑ d, a d ^ p = b c ^ p / ∑ d, b d ^ p) ↔ ∀ c, a c / ∑ d, a d = b c / ∑ d, b d := by
  have pos : ∀ {x : Fin n → ℝ}, (∀ c, 0 ≤ x c) → 0 < ∑ c, x c → 0 < ∑ c, x c ^ p := fun {x} hx s => by
    obtain ⟨c, -, hc⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : Fin n => (0 : ℝ)) (g := x) (by simpa using s)
    exact Finset.sum_pos' (fun c _ => pow_nonneg (hx c) p) ⟨c, Finset.mem_univ _, pow_pos hc p⟩
  have pa := pos ha sa; have pb := pos hb sb
  constructor
  · intro h
    set r := ((∑ d, a d ^ p) / ∑ d, b d ^ p) ^ ((p : ℝ)⁻¹) with hr
    have r0 : 0 ≤ r := Real.rpow_nonneg (div_nonneg pa.le pb.le) _
    have rp : r ^ p = (∑ d, a d ^ p) / ∑ d, b d ^ p := Real.rpow_inv_natCast_pow (div_nonneg pa.le pb.le) hp
    have each : ∀ c, a c = r * b c := fun c => by
      have k := h c
      rw [div_eq_div_iff pa.ne' pb.ne'] at k
      refine (pow_left_inj₀ (ha c) (mul_nonneg r0 (hb c)) hp).1 ?_
      rw [mul_pow, rp]; field_simp; linarith
    have r1 : r ≠ 0 := fun z => by simp [each, z] at sa
    intro c
    simp only [each, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ r1
  · intro h
    have r1 : (∑ d, a d) / ∑ d, b d ≠ 0 := (div_pos sa sb).ne'
    have each : ∀ c, a c = (∑ d, a d) / (∑ d, b d) * b c := fun c => by
      have k := h c
      rw [div_eq_div_iff sa.ne' sb.ne'] at k
      field_simp; linarith
    intro c
    set r := (∑ d, a d) / ∑ d, b d
    have q : ∀ c, a c ^ p = r ^ p * b c ^ p := fun c => by rw [each c, mul_pow]
    simp only [q, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (pow_ne_zero p r1)

end Minimal.Stages.Own.Two.Traces.Keep

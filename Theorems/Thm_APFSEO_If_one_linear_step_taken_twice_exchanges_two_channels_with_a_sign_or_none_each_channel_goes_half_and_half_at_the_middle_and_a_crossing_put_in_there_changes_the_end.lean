/-
name: APFSEO_If_one_linear_step_taken_twice_exchanges_two_channels_with_a_sign_or_none_each_channel_goes_half_and_half_at_the_middle_and_a_crossing_put_in_there_changes_the_end
title: If one linear step taken twice exchanges two channels, with a sign or none, each channel goes half and half at the middle, and a crossing put in there changes the end
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does a Mobius flip force a superposition?" (Closet apf-seo/mobius-superposition-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. axis_invariant, beyond_words, no_boolean_root, no_classical_affine_root: no finite run of the strip's own moves, no rule on the two labels alone and no fixed chance update is such a half step.
 2. forced_balance, preserves_weight, interference: every linear half step sends each channel to equal squared sizes, keeps the total, and tells at the end whether a crossing was put in at the middle.
 3. flip_superposition, unsigned_requires_nonreal: said of the plain exchange, where the half step cannot be real.
 4. halfRound_ok, halfFlip_ok, clock_countermodel: such steps exist for both returns; and with a second bit that keeps the place on the strip, a plain two-step rule does the exchange.
note: That there is a linear step that can be repeated is a premise. The flip alone does not give it. An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoChannelsOfTheStripAndALinearStepThatTakenTwiceIsTheExchange
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether

set_option autoImplicit false

namespace MobiusStudy

open APFOccupant.StripForm

open Complex

open scoped ComplexConjugate

theorem axis_invariant {v w : Ket} (h : Reach v w) (hv : OnAxis v) : OnAxis w := by
  induction h with
  | initial => exact hv
  | swap _ ih => exact ih.symm
  | cross _ ih => simpa only [OnAxis, crossOne, neg_eq_zero] using ih
  | forward _ ih => simpa only [OnAxis, APFOccupant.StripForm.round, crossOne, reenter, neg_eq_zero] using ih.symm
  | backward _ ih => simpa only [OnAxis, roundBack, crossOne, reenter, neg_eq_zero] using ih.symm

theorem opposite_rounds_cancel (v : Ket) : bothWays v = 0 := by
  apply Prod.ext <;> simp [bothWays, APFOccupant.StripForm.round, roundBack, reenter, crossOne]

theorem different_returns (v : Ket) :
    reenter (reenter v) = v ∧ APFOccupant.StripForm.round (APFOccupant.StripForm.round v) = -v := by
  exact ⟨rfl, rfl⟩

theorem clock_countermodel (b k : Bool) : tick (tick (b, k)) = (!b, k) := by
  cases b <;> cases k <;> rfl

/-- On the two visible labels alone a deterministic square root is impossible. -/
theorem no_boolean_root (f : Bool → Bool) : ¬ ∀ b, f (f b) = !b := by
  intro h
  have h₀ := h false
  have h₁ := h true
  cases e₀ : f false <;> cases e₁ : f true <;> simp [e₀, e₁] at h₀ h₁

theorem unsigned (v : Ket) : exchange 1 v = reenter v := by
  simp [exchange, reenter]

theorem signed (v : Ket) : exchange (-1) v = APFOccupant.StripForm.round v := by
  simp [exchange, APFOccupant.StripForm.round, crossOne, reenter]

/-- Commutation with its own square fixes the second column from the first. -/
theorem column {s : ℂ} {Uo : Op} (h : Half s Uo) :
    Uo ket1 = exchange s (Uo ket0) := by
  have e : Uo (Uo ket0) = ket1 := by simpa [exchange, ket0, ket1] using h ket0
  rw [← h (Uo ket0), e]

theorem formula {s : ℂ} {Uo : Op} (h : Half s Uo) (v : Ket) :
    Uo v = ((Uo ket0).1 * v.1 + s * (Uo ket0).2 * v.2,
           (Uo ket0).2 * v.1 + (Uo ket0).1 * v.2) := by
  have split : v = v.1 • ket0 + v.2 • ket1 := by
    simp [ket0, ket1]
  calc
    Uo v = Uo (v.1 • ket0 + v.2 • ket1) := congrArg Uo split
    _ = _ := by
      rw [map_add, map_smul, map_smul, column h]
      apply Prod.ext <;> simp [exchange] <;> ring

theorem constraints {s : ℂ} {Uo : Op} (h : Half s Uo) :
    (Uo ket0).1 ^ 2 + s * (Uo ket0).2 ^ 2 = 0 ∧
    2 * (Uo ket0).1 * (Uo ket0).2 = 1 := by
  have e : Uo (Uo ket0) = ket1 := by simpa [exchange, ket0, ket1] using h ket0
  rw [formula h (Uo ket0)] at e
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  dsimp [ket1] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination h₂

/-- The modulus-one phase is the only metric premise. Neither balanced
    coefficients nor preservation of length by Uo is postulated. -/
theorem forced_balance {s : ℂ} {Uo : Op} (hs : normSq s = 1) (h : Half s Uo) :
    Balanced (Uo ket0) ∧ Balanced (Uo ket1) := by
  obtain ⟨h₁, h₂⟩ := constraints h
  have hnorm := congrArg normSq (eq_neg_of_add_eq_zero_left h₁)
  rw [map_pow, normSq_neg, map_mul, hs, one_mul, map_pow] at hnorm
  have eq := (sq_eq_sq₀ (normSq_nonneg _) (normSq_nonneg _)).mp hnorm
  have hp := congrArg normSq h₂
  have two : normSq 2 = 4 := by norm_num [normSq_apply]
  rw [map_mul, map_mul, two, map_one, ← eq] at hp
  have a : normSq (Uo ket0).1 = 1 / 2 := by
    nlinarith [normSq_nonneg (Uo ket0).1]
  have b := eq.symm.trans a
  refine ⟨⟨a, b⟩, ?_⟩
  rw [column h]
  simp [Balanced, exchange, map_mul, hs, a, b]

theorem balanced_normalized {v : Ket} (h : Balanced v) :
    weight v = 1 ∧ ¬ OnAxis v := by
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · rw [weight, h₁,h₂]; norm_num
  · rintro (hz|hz)
    · rw [hz, map_zero] at h₁
      norm_num at h₁
    · rw [hz, map_zero] at h₂
      norm_num at h₂

/-- No finite word in the original exchanges and sign changes supplies this step. -/
theorem beyond_words {s : ℂ} {Uo : Op} (hs : normSq s = 1) (h : Half s Uo) :
    ¬ Reach ket0 (Uo ket0) := by
  intro run
  exact (balanced_normalized (forced_balance hs h).1).2
    (axis_invariant run (Or.inr rfl))

/-- Inserting the existing crossing changes only relative sign at the midpoint,
    yet moves the final output to the other axis, for EVERY such root. -/
theorem interference {s : ℂ} {Uo : Op} (hs : normSq s = 1) (h : Half s Uo) :
    Balanced (Uo ket0) ∧ Balanced (crossOne (Uo ket0)) ∧
    Uo (Uo ket0) = ket1 ∧
    ∃ c : ℂ, normSq c = 1 ∧ Uo (crossOne (Uo ket0)) = c • ket0 := by
  have bal := (forced_balance hs h).1
  have cancel := (constraints h).1
  refine ⟨bal, ?_, ?_, -2 * (Uo ket0).1 ^ 2, ?_, ?_⟩
  · simpa [Balanced, crossOne, normSq_neg] using bal
  · simpa [ket0, ket1, exchange] using h ket0
  · have two : normSq 2 = 4 := by norm_num [normSq_apply]
    rw [map_mul, normSq_neg, two, map_pow, bal.1]
    norm_num
  · rw [formula h (crossOne _)]
    apply Prod.ext
    · simp [ket0, crossOne]
      unfold ket0 at cancel
      linear_combination cancel
    · simp [ket0, crossOne]
      ring

/-- Cancellation of the two cross terms follows from the square-root equations. -/
private theorem orthogonal {a b c : ℂ}
    (ha : normSq a = 1 / 2) (hc : normSq c = 1 / 2) (he : a^2 + b * c = 0) :
    a * conj c + b * conj a = 0 := by
  have hn : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    norm_num at ha
  have hh : a * conj a = c * conj c := by rw [mul_conj, mul_conj, ha, hc]
  apply mul_left_cancel₀ hn
  linear_combination conj c * he + b * hh

/-- The same premises force norm preservation on ALL complex superpositions.
    The ambient norm here is the sum-of-squares norm squared, not the default
    product norm on a Lean pair. -/
theorem preserves_weight {s : ℂ} {Uo : Op} (hs : normSq s = 1) (h : Half s Uo)
    (v : Ket) : weight (Uo v) = weight v := by
  let a := (Uo ket0).1
  let b := (Uo ket0).2
  let c := s * b
  obtain ⟨ha,hb⟩ := (forced_balance hs h).1
  change normSq a = 1 / 2 at ha
  change normSq b = 1 / 2 at hb
  have hc : normSq c = 1 / 2 := by rw [show c = s * b from rfl, map_mul, hs, hb, one_mul]
  have he : a ^ 2 + b * c = 0 := by
    unfold c a b
    linear_combination (constraints h).1
  have ortho := orthogonal ha hc he
  have hx : a * v.1 * conj (c * v.2) + b * v.1 * conj (a * v.2) = 0 := by
    simp only [map_mul]
    linear_combination v.1 * conj v.2 * ortho
  have hre := congrArg Complex.re hx
  rw [Complex.add_re, Complex.zero_re] at hre
  simp only [map_mul] at hre
  rw [formula h v]
  change normSq (a * v.1 + c * v.2) + normSq (b * v.1 + a * v.2) =
    normSq v.1 + normSq v.2
  rw [normSq_add, normSq_add]
  simp only [map_mul, ha, hb, hc]
  linarith

theorem mix_formula (s a b : ℂ) (v : Ket) :
    mix s a b v = a • v + b • exchange s v := by
  apply Prod.ext <;> simp [mix, exchange] <;> ring

theorem mix_half {s a b : ℂ} (hx : a ^ 2 + s * b ^ 2 = 0)
    (hy : 2 * a * b = 1) : Half s (mix s a b) := by
  intro v
  apply Prod.ext
  · change a * (a * v.1 + s * b * v.2) + s * b * (b * v.1 + a * v.2) = s * v.2
    linear_combination v.1 * hx + s * v.2 * hy
  · change b * (a * v.1 + s * b * v.2) + a * (b * v.1 + a * v.2) = v.1
    linear_combination v.2 * hx + v.1 * hy

theorem r_square : r ^ 2 = 1 / 2 := by
  unfold r
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem halfRound_ok : Half (-1) halfRound := by
  apply mix_half
  · ring
  · linear_combination 2 * r_square

theorem halfRound_on_strip (v : Ket) :
    halfRound v = r • (v + APFOccupant.StripForm.round v) ∧
    halfRound (halfRound v) = APFOccupant.StripForm.round v := by
  constructor
  · rw [halfRound, mix_formula, signed, smul_add]
  · exact (halfRound_ok v).trans (signed v)

theorem plus_and_minus :
    halfRound ket0 = (r, r) ∧ halfRound ket1 = (-r, r) ∧
    halfRound (r, r) = ket1 ∧ halfRound (-r, r) = -ket0 := by
  have h₀ : halfRound ket0 = (r, r) := by simp [halfRound, mix, ket0]
  have h₁ : halfRound ket1 = (-r, r) := by simp [halfRound, mix, ket1]
  refine ⟨h₀, h₁, ?_, ?_⟩
  · rw [← h₀, (halfRound_on_strip ket0).2]
    simp [ket0, ket1, APFOccupant.StripForm.round, reenter, crossOne]
  · rw [← h₁, (halfRound_on_strip ket1).2]
    simp [ket0, ket1, APFOccupant.StripForm.round, reenter, crossOne]

theorem halfFlip_ok : Half 1 halfFlip := by
  apply mix_half
  · linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · linear_combination (-1 / 2 : ℂ) * Complex.I_sq

theorem halfFlip_on_strip (v : Ket) :
    halfFlip (halfFlip v) = reenter v := (halfFlip_ok v).trans (unsigned v)

/-- A fixed classical two-state stochastic update acts affinely on the
    weight p of one state. Its square cannot swap the two extremes. No
    hypotheses on the coefficients are needed, even positivity. -/
theorem no_classical_affine_root (a b : ℝ) :
    ¬ ((a * (a * 0 + b) + b = 1) ∧ (a * (a * 1 + b) + b = 0)) := by
  rintro ⟨h₀, h₁⟩
  nlinarith [sq_nonneg a]

/-- A weaker result stated without amplitudes, vector addition, or complex
    numbers. The response of a symmetric, invariant test is balanced if
    the two endpoint scores add to one at the midpoint. These are explicit
    extra hypotheses and give scores alone, not coherent preparation. -/
theorem midpoint_scores {S : Type*} (test : S → S → ℝ) (F : S → S) (p q : S)
    (twice : F (F p) = q)
    (symm : ∀ x y, test x y = test y x)
    (invariant : ∀ x y, test (F x) (F y) = test x y)
    (complete : test p (F p) + test q (F p) = 1) :
    test p (F p) = 1 / 2 ∧ test q (F p) = 1 / 2 := by
  have h := invariant p (F p)
  rw [twice, symm (F p) q] at h
  constructor <;> linarith

/-- The first column of a linear root of the unsigned re-entry cannot be real.
    The explicit real-coefficient root halfRound belongs to the SIGNED action. -/
theorem unsigned_requires_nonreal {Uo : Op} (h : Half 1 Uo) (x y : ℝ)
    (e : Uo ket0 = ((x : ℂ), (y : ℂ))) : False := by
  obtain ⟨h₁,h₂⟩ := constraints h
  rw [e] at h₁ h₂
  have hz : x ^ 2 + y ^ 2 = 0 := by
    apply Complex.ofReal_injective
    simpa using h₁
  have hx : x = 0 := by nlinarith [sq_nonneg y]
  simp [hx] at h₂

/-- Direct interface to the website operation, without exposing a phase parameter. -/
theorem flip_superposition (Uo : Op) (h : ∀ v : Ket, Uo (Uo v) = reenter v) :
    Balanced (Uo ket0) ∧ Balanced (Uo ket1) ∧
    (∀ v, weight (Uo v) = weight v) ∧
    ¬ Reach ket0 (Uo ket0) ∧
    (∃ c : ℂ, normSq c = 1 ∧ Uo (crossOne (Uo ket0)) = c • ket0) := by
  have root : Half 1 Uo := fun v => (h v).trans (unsigned v).symm
  have unit : normSq 1 = 1 := map_one _
  obtain ⟨h₀,h₁⟩ := forced_balance unit root
  exact ⟨h₀, h₁, preserves_weight unit root, beyond_words unit root,
    (interference unit root).2.2.2⟩

end MobiusStudy

/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 295, 2026-11-29; not gated, not reviewed)
name: APFProc_under_the_laws_of_a_turn_that_never_comes_back_and_a_balanced_quarter_turn_with_retries_every_unitary_channel_is_in_every_set
title: For any family of sets of channels that meets the laws of a turn instrument with a turn that never comes back, at each situation, and a quarter-turn instrument whose successes turn by a turn about the third axis by one or minus one, a balanced quarter turn and a turn about the third axis, and whose misses turn about the third axis, with or without first exchanging the two parts, each branch steered on from where it ends, every unitary's channel is in every set; and for any family of realizable sets that meets the step laws, every unitary is approached by its own members
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 08:21 Pacific: "Proceed as advised"; this seat's RULING of 08:27,
 piece 1. The author, 09:29: "Leave a note for SB in the mailbox and then proceed as advised" (this seat's MSG_221:
 Sib's calls 67 to 73 with this seat's two riders, the second a turn instrument for each situation). Sib's MSG_218
 of 08:41 (reading (ii)) and MSG_219 of 08:53 (a success is D(α) Q D(±1)). The author, 11:04: "Excellent
 proceed"; this seat's NOTE of 11:16 (a miss may exchange the two parts).
 Def_APFProc_ChannelsOnAWaysNumberTheirNearnessAndTheLawsOfATurnThatNeverComesBackAndABalancedQuarterTurnWithRetries
 (pass 295); Thm_APFProc_every_unitary_is_a_phase_times_a_turn_about_the_third_axis_a_balanced_quarter_turn_a_turn_the_quarter_turn_again_and_a_turn
 (pass 291: unitary_mul, entries_DVD, entry_mul_D, align, half, flip_entry, half_of_zero); Sib's steering-limit
 theorem file of 2026-11-29 (uniform_powers, G_near and the lemmas on Small), whose proof of diag_inv this file's
 attempt and pre_turn follow step for step.
status: Theorems about two by two complex matrices, channels on them, and the laws as hypotheses. No world is named.
 Which world meets the laws, and under which conditions, is a separate question (piece 3 of the RULING of 08:27).
statement: in words.
 1. (norm_of_normSq, mul_star_unit, ad_mul, ad_one_eq, ad_smul, ad_sub, small_ad, unit_cancel, K_unitary,
    sign_norm, rem_form, rem_unitary) The channel of a product is the channels in turn; of one, every state left as it
    is; a phase drops out; a unitary's channel keeps Small; what is left of X after a unitary K is X Kᴴ.
    (swap_ct, swap_unitary, swap_entry0, entry01_mul_D, miss_unitary, miss_rem, half_of_one_zero, balanced_swap) The
    exchange of the parts is its own adjoint and unitary, and on the right exchanges the first row's entries; a miss
    is unitary, and what it leaves of A D b is A D (b γ̄), the parts then exchanged or not; a unitary whose first
    row's second entry is nought, taken before Qᴴ for a balanced Q, has first entry of squared length one half; so
    does a balanced unitary with its parts exchanged.
 2. (near_trans, near_mono, near_unitaries, near_turn) Nearness adds; the channels of two unitaries are no more than
    two apart; turning first about the third axis by q moves a unitary's channel by at most twice |q - 1|.
 3. (sum_ite_w, attempt, pre_turn) Under the laws, at any situation: from a member e-near a unitary X's channel, for
    every turn r about the third axis and every ε above nought, a member (e + ε)-near the channel of X taken after
    D r. That situation's turn instrument is run again and again, steered by what it gives, as in Sib's diag_inv.
 4. (turns_in_every_set) Under the laws, every turn about the third axis is in every set.
 5. (quarter_step) One run of a quarter-turn instrument at s, each branch steered on to a member near what is left of X
    at the situation where that branch ends, gives a member near X's channel, the errors weighted by the branches;
    each miss may be any unitary.
 6. (lift_approx) Under the laws: let every set have members e-near the channels of a class P, let a class Pn hold
    unitaries only and be kept by a turn about the third axis taken first and by the exchange of the parts, and let every member A of Pn, for every
    balanced quarter turn Q, have one turn b with A (D b) Kᴴ in P for every success K = D α Q D β (β one or minus
    one). Then every set has members (e + 2 (1 - q)ⁿ + ε)-near the channels of Pn, for every n and every ε above
    nought: the instrument is retried on its misses.
 7. (zero_entry_approx) Under the laws: from members e-near the unitaries whose first entry has squared length one
    half, members near the unitaries with a nought in the first row (6, with half_of_zero and half_of_one_zero).
 8. (balanced_in_every_set) Under the laws, every unitary whose first entry has squared length one half is in every
    set. At each run the turn taken first is set for the sign whose successes weigh at least q / 2; a success of
    that sign leaves a turn about the third axis, a success of the other sign leaves a unitary with first entry
    nought (flip_entry), treated by 7, and a miss, its parts exchanged or not, is retried. The error falls as 2 (1 - q / 2)ᵐ.
 9. (every_unitary_channel_in_every_set) Under the laws, every unitary's channel is in every set (6 with P the class of
    8, and half, which serves both signs).
 10. (every_unitary_channel_approached) So under the laws, for every situation s, every unitary A and every ε above
    nought, some member of the set at s is ε-near A's channel.
 11. (near_refl, near_mix, near_add_chan, approached_meets_the_laws) If a family R meets the step laws (the identity,
    a turn instrument at each situation, the quarter-turn instrument), then the channels approached by R's members
    meet all the laws, closure included.
 12. (every_unitary_approached_by_members) So for any family R of sets that meets the step laws, for every situation
    s, every unitary A and every ε above nought, some member of R s is ε-near A's channel: the shape of row 117's
    KProcessUnitary, with no closure asked of R.
note: Pass 295 redraws pass 292's file (row 140, matched by Sib) for misses that may exchange the two parts, as the
 quarter word's do after the opposite-side mark: quarter_step takes any unitary miss, lift_approx asks its class to be
 kept by the exchange, and the class of 7 widens from a nought first entry to a nought in the first row, which the
 exchange keeps. Pass 292 redrew pass 291's file before it was read back: the turn instrument is one for each situation, and 11 and 12
 are new, so that a family of realizable processes need meet only the step laws. No composition of members and no
 linearity of members is used. Misses may end at another situation with another quarter turn, so the route runs
 through classes, not through one fixed factorization. The sign β on successes follows Sib's finding of 08:51. Not
 typed here: the world's gadgets with every branch typed (Sib's piece 2), the identification of places, the reset of
 a way whose state the records fix (Sib's call 68), or that the bridge's processes meet the step laws (piece 3). No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFProc_ChannelsOnAWaysNumberTheirNearnessAndTheLawsOfATurnThatNeverComesBackAndABalancedQuarterTurnWithRetries
import Theorems.Thm_APFProc_every_unitary_is_a_phase_times_a_turn_about_the_third_axis_a_balanced_quarter_turn_a_turn_the_quarter_turn_again_and_a_turn
import Theorems.Thm_APFSib_the_steering_limit_from_a_turn_that_never_comes_back_a_reading_along_the_second_axis_and_a_balanced_quarter_turn_every_positive_contraction_is_approached

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFProc.Channels

/-! ## 1. Channels of matrices, and nearness -/

theorem norm_of_normSq (z : ℂ) (h : Complex.normSq z = 1) : ‖z‖ = 1 := by
  have h2 : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact h
  have hn := norm_nonneg z
  have h3 : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

theorem mul_star_unit (u : ℂ) (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [mul_comm]; exact star_mul_self_unit u hu

theorem ad_mul (M N ρ : M2) : ad (M * N) ρ = ad M (ad N ρ) := by
  simp only [ad, conjTranspose_mul, Matrix.mul_assoc]

theorem ad_one_eq : ad 1 = fun ρ => ρ := by
  funext ρ; simp [ad]

theorem ad_smul (l : ℂ) (hl : ‖l‖ = 1) (M : M2) : ad (l • M) = ad M := by
  funext ρ
  simp only [ad, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [star_mul_self_unit l hl, one_smul]

theorem ad_sub (M ρ σ : M2) : ad M ρ - ad M σ = ad M (ρ - σ) := by
  simp only [ad, Matrix.mul_sub, Matrix.sub_mul]

theorem small_ad (M : M2) (hM : Mᴴ * M = 1) {a : ℝ} {ρ : M2} (h : Small a ρ) : Small a (ad M ρ) := by
  have := small_conj (Mᴴ) (conjTranspose_unitary M hM) h
  rwa [conjTranspose_conjTranspose] at this

theorem near_trans {a b : ℝ} {F G H : Chan} (h1 : NearC a F G) (h2 : NearC b G H) : NearC (a + b) F H :=
  fun ρ hρ => small_trans (h1 ρ hρ) (h2 ρ hρ)

theorem near_mono {a b : ℝ} {F G : Chan} (h : NearC a F G) (hab : a ≤ b) : NearC b F G :=
  fun ρ hρ => small_mono (h ρ hρ) hab

/-- The channels of two unitaries are no more than two apart. -/
theorem near_unitaries (A B : M2) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : NearC 2 (ad A) (ad B) := by
  intro ρ hρ
  have := small_add (small_ad A hA hρ) (small_neg (small_ad B hB hρ))
  rw [← sub_eq_add_neg] at this
  exact small_mono this (by norm_num)

/-- Turning first about the third axis by q moves a unitary's channel by at most twice the distance of q from one. -/
theorem near_turn (X : M2) (hX : Xᴴ * X = 1) (q : ℂ) (hq : ‖q‖ = 1) :
    NearC (2 * ‖q - 1‖) (ad X) (ad (X * D q)) := by
  intro ρ hρ
  rw [ad_mul, ad_sub]
  apply small_ad X hX
  have g := G_near ρ hρ (star q) (norm_star_unit q hq)
  rw [D_ct (star q), star_star, ← D_ct q] at g
  have hqs : ‖star q - 1‖ = ‖q - 1‖ := by rw [← norm_star, star_sub, star_star, star_one]
  rw [hqs] at g
  exact small_sub_comm g

/-! ## 2. Under the laws: a turn about the third axis taken first -/

/-! The sum over the turn instrument's branches, with one branch apart. -/

theorem sum_ite_w {n : ℕ} (w : Fin n → ℝ) (hws : ∑ j, w j = 1) (j0 : Fin n) (a b : ℝ) :
    ∑ j, w j * (if j = j0 then a else b) = w j0 * a + (1 - w j0) * b := by
  have h : ∀ j, w j * (if j = j0 then a else b) = w j * b + (if j = j0 then w j * (a - b) else 0) := by
    intro j; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, ← Finset.sum_mul, hws,
    Finset.sum_ite_eq' Finset.univ j0 (fun j => w j * (a - b))]
  simp only [Finset.mem_univ, if_true]; ring

/-- One attempt with the turn instrument, k times over on the branch whose turn never comes back. -/
theorem attempt {S : Type} {C : S → Set Chan} (s : S) {n : ℕ} {w : Fin n → ℝ} {u : Fin n → ℂ} {j0 : Fin n}
    (hw0 : ∀ j, 0 ≤ w j) (hws : ∑ j, w j = 1) (hu : ∀ j, ‖u j‖ = 1)
    (hturn : ∀ Ψ : Fin n → Chan, (∀ j, Ψ j ∈ C s) →
      (fun ρ => ∑ j, ((w j : ℝ) : ℂ) • Ψ j (ad (D (u j)) ρ)) ∈ C s)
    (X : M2) (β : ℝ)
    (hfall : ∀ r : ℂ, ‖r‖ = 1 → ∃ F ∈ C s, NearC β F (ad (X * D r))) :
    ∀ (k : ℕ) (δg : ℝ) (r : ℂ), ‖r‖ = 1 →
      (∃ F ∈ C s, NearC δg F (ad (X * D (r * star (u j0) ^ k)))) →
      ∃ F ∈ C s, NearC (w j0 ^ k * δg + (1 - w j0 ^ k) * β) F (ad (X * D r)) := by
  intro k
  induction k with
  | zero =>
    intro δg r _ hgood
    simpa using hgood
  | succ k ih =>
    intro δg r hr hgood
    have hu0 := hu j0
    have hr' : ‖r * star (u j0)‖ = 1 := norm_mul_unit _ _ hr (norm_star_unit _ hu0)
    have hgood' : ∃ F ∈ C s, NearC δg F (ad (X * D (r * star (u j0) * star (u j0) ^ k))) := by
      have e : r * star (u j0) * star (u j0) ^ k = r * star (u j0) ^ (k + 1) := by ring
      rw [e]; exact hgood
    have h0 := ih δg (r * star (u j0)) hr' hgood'
    set e0 := w j0 ^ k * δg + (1 - w j0 ^ k) * β with he0
    have hex : ∀ j, ∃ F ∈ C s, NearC (if j = j0 then e0 else β) F (ad (X * D (r * star (u j)))) := by
      intro j
      split_ifs with hj
      · subst hj; exact h0
      · exact hfall _ (norm_mul_unit _ _ hr (norm_star_unit _ (hu j)))
    choose F hFA hFs using hex
    refine ⟨_, hturn F hFA, ?_⟩
    intro ρ hρ
    beta_reduce
    have hs : ∀ j, ad (X * D (r * star (u j))) (ad (D (u j)) ρ) = ad (X * D r) ρ := by
      intro j
      rw [← ad_mul, Matrix.mul_assoc, D_mul, mul_assoc, star_mul_self_unit _ (hu j), mul_one]
    have hw : (∑ j, ((w j : ℝ) : ℂ)) = 1 := by exact_mod_cast hws
    have ediff : (∑ j, ((w j : ℝ) : ℂ) • F j (ad (D (u j)) ρ)) - ad (X * D r) ρ =
        ∑ j, ((w j : ℝ) : ℂ) • (F j (ad (D (u j)) ρ) - ad (X * D (r * star (u j))) (ad (D (u j)) ρ)) := by
      simp_rw [hs, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    rw [ediff]
    have hsm := small_finsum Finset.univ (fun j => w j * (if j = j0 then e0 else β)) _
      (fun j _ => small_smul (w j) (hw0 j)
        (hFs j _ (small_ad _ (D_unitary _ (hu j)) hρ)))
    refine small_mono hsm (le_of_eq ?_)
    rw [sum_ite_w w hws j0 e0 β, he0]; ring

section Laws

variable {S : Type} {C : S → Set Chan} (L : ProcLaws C)
include L

theorem q_le_one (s : S) : L.q ≤ 1 := by
  obtain ⟨Q, -, -, -, m, wS, α, β, sS, m', wM, γ, P, sM, hS, hM, hq, hsum, -⟩ := L.quarter s
  have : 0 ≤ ∑ j, wM j := Finset.sum_nonneg (fun j _ => hM j)
  linarith

/-- Under the laws, a member near a unitary's channel gives a member about as near to that unitary taken after any
turn about the third axis. -/
theorem pre_turn (s : S) (X : M2) (hX : Xᴴ * X = 1) (e : ℝ) (Φ0 : Chan) (hΦ0 : Φ0 ∈ C s)
    (hn : NearC e Φ0 (ad X)) (r : ℂ) (hr : ‖r‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ F ∈ C s, NearC (e + ε) F (ad (X * D r)) := by
  obtain ⟨n, w, u, j0, hwn, hws, hu, hw0, hw0lt, hfree, hturn⟩ := L.turn s
  have hu0 := hu j0
  obtain ⟨K, hK⟩ := uniform_powers (u j0) hu0 hfree (ε / 4) (by linarith)
  set c := w j0 ^ K with hc
  have hc0 : 0 < c := pow_pos hw0 K
  have hc1 : c ≤ 1 := pow_le_one₀ hw0.le (hw0lt.le)
  have retry : ∀ m : ℕ, ∀ r' : ℂ, ‖r'‖ = 1 →
      ∃ F ∈ C s, NearC (e + 2 * (ε / 4) + 2 * (1 - c) ^ m) F (ad (X * D r')) := by
    intro m
    induction m with
    | zero =>
      intro r' hr'
      have hXr : (X * D r')ᴴ * (X * D r') = 1 := APFProc.Euler.unitary_mul _ _ hX (D_unitary r' hr')
      refine ⟨Φ0, hΦ0, near_mono (near_trans hn (near_unitaries X (X * D r') hX hXr)) ?_⟩
      rw [pow_zero]; linarith
    | succ m ih =>
      intro r' hr'
      obtain ⟨k, hkK, hk⟩ := hK r' hr'
      have hq : ‖r' * star (u j0) ^ k‖ = 1 := by
        rw [norm_mul, norm_pow, norm_star, hu0, one_pow, mul_one, hr']
      have hq1 : ‖r' * star (u j0) ^ k - 1‖ = ‖r' - u j0 ^ k‖ := by
        have : r' * star (u j0) ^ k - 1 = (r' - u j0 ^ k) * star (u j0) ^ k := by
          have h1 : u j0 ^ k * star (u j0) ^ k = 1 := by
            rw [← mul_pow, mul_comm, star_mul_self_unit _ hu0, one_pow]
          linear_combination (1 : ℂ) * h1
        rw [this, norm_mul, norm_pow, norm_star, hu0, one_pow, mul_one]
      have hgood : ∃ F ∈ C s, NearC (e + 2 * (ε / 4)) F (ad (X * D (r' * star (u j0) ^ k))) := by
        refine ⟨Φ0, hΦ0, near_mono (near_trans hn (near_turn X hX _ hq)) ?_⟩
        rw [hq1]; linarith
      obtain ⟨F, hF, hFs⟩ := attempt s hwn hws hu hturn X _ ih k _ r' hr' hgood
      refine ⟨F, hF, near_mono hFs ?_⟩
      have hwk : c ≤ w j0 ^ k := pow_le_pow_of_le_one hw0.le (hw0lt.le) hkK
      have hwk1 : w j0 ^ k ≤ 1 := pow_le_one₀ hw0.le (hw0lt.le)
      have hpm : 0 ≤ (1 - c) ^ m := pow_nonneg (by linarith) m
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 - w j0 ^ k ≤ 1 - c by linarith) hpm]
  have hlt : 1 - c < 1 := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith) hlt
  obtain ⟨F, hF, hFs⟩ := retry m r hr
  exact ⟨F, hF, near_mono hFs (by linarith)⟩

/-- Under the laws, every turn about the third axis is in every set. -/
theorem turns_in_every_set (s : S) (r : ℂ) (hr : ‖r‖ = 1) : ad (D r) ∈ C s := by
  apply L.closed
  intro δ hδ
  have h0 : NearC 0 (fun ρ => ρ) (ad 1) := fun ρ _ => by
    rw [ad_one_eq, sub_self]; exact small_zero 0 le_rfl
  obtain ⟨F, hF, hFs⟩ := pre_turn L s 1 (by simp) 0 _ (L.id_mem s) h0 r hr δ hδ
  rw [Matrix.one_mul, zero_add] at hFs
  exact ⟨F, hF, hFs⟩

end Laws

/-! ## 3. Under the laws: one run of the quarter-turn instrument -/

theorem unit_cancel (X K ρ : M2) (hK : Kᴴ * K = 1) : ad (X * Kᴴ) (ad K ρ) = ad X ρ := by
  rw [← ad_mul, Matrix.mul_assoc, hK, Matrix.mul_one]

theorem K_unitary (α β : ℂ) (Q : M2) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hQ : Qᴴ * Q = 1) :
    (D α * Q * D β)ᴴ * (D α * Q * D β) = 1 :=
  APFProc.Euler.unitary_mul _ _ (APFProc.Euler.unitary_mul _ _ (D_unitary α hα) hQ) (D_unitary β hβ)

theorem sign_norm (β : ℂ) (h : β = 1 ∨ β = -1) : ‖β‖ = 1 := by
  rcases h with h | h <;> simp [h]

theorem rem_form (A : M2) (b α β : ℂ) (Q : M2) :
    A * D b * (D α * Q * D β)ᴴ = A * D (b * star β) * Qᴴ * D (star α) := by
  rw [conjTranspose_mul, conjTranspose_mul, D_ct, D_ct]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D b) (D (star β)), D_mul]

theorem rem_unitary (A : M2) (hA : Aᴴ * A = 1) (b α β : ℂ) (Q : M2) (hb : ‖b‖ = 1) (hα : ‖α‖ = 1)
    (hβ : ‖β‖ = 1) (hQ : Qᴴ * Q = 1) : (A * D b * (D α * Q * D β)ᴴ)ᴴ * (A * D b * (D α * Q * D β)ᴴ) = 1 :=
  APFProc.Euler.unitary_mul _ _ (APFProc.Euler.unitary_mul _ _ hA (D_unitary b hb))
    (conjTranspose_unitary _ (K_unitary α β Q hα hβ hQ))

theorem swap_ct : swapSidesᴴ = swapSides := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapSides]

theorem swap_unitary : swapSidesᴴ * swapSides = 1 := by
  rw [swap_ct]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapSides, Matrix.mul_apply, Fin.sum_univ_two]

theorem swap_entry0 (M : M2) : (M * swapSides) 0 0 = M 0 1 ∧ (M * swapSides) 0 1 = M 0 0 := by
  simp [swapSides, Matrix.mul_apply, Fin.sum_univ_two]

theorem entry01_mul_D (M : M2) (c : ℂ) : (M * D c) 0 1 = M 0 1 * c := by
  simp [D, Matrix.mul_apply, Fin.sum_univ_two]

/-- A miss, a turn about the third axis with or without the exchange of the two parts first, is unitary. -/
theorem miss_unitary (P : M2) (γ : ℂ) (hγ : ‖γ‖ = 1) (h : P = D γ ∨ P = swapSides * D γ) : Pᴴ * P = 1 := by
  rcases h with h | h
  · rw [h]; exact D_unitary γ hγ
  · rw [h]; exact APFProc.Euler.unitary_mul _ _ swap_unitary (D_unitary γ hγ)

/-- What is left of A D b after a miss: A turned about the third axis, then the parts exchanged or not. -/
theorem miss_rem (A : M2) (b γ : ℂ) (P : M2) (h : P = D γ ∨ P = swapSides * D γ) :
    A * D b * Pᴴ = A * D (b * star γ) ∨ A * D b * Pᴴ = A * D (b * star γ) * swapSides := by
  rcases h with h | h
  · left; rw [h, D_ct, Matrix.mul_assoc, D_mul]
  · right
    rw [h, conjTranspose_mul, swap_ct, D_ct]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D b), D_mul]

theorem half_of_one_zero (A Q : M2) (hA : Aᴴ * A = 1) (hA1 : A 0 1 = 0) (h0 : Complex.normSq (Q 0 0) = 1 / 2)
    (b : ℂ) : Complex.normSq ((A * D b * Qᴴ) 0 0) = 1 / 2 := by
  have ar := APFProc.Euler.row_facts A hA
  rw [hA1, map_zero, add_zero] at ar
  rw [APFProc.Euler.entry_ADQ, hA1, zero_mul, zero_mul, add_zero, Complex.normSq_mul, ar,
    show Complex.normSq (star (Q 0 0)) = Complex.normSq (Q 0 0) from Complex.normSq_conj _, h0]
  ring

theorem balanced_swap (A : M2) (hA : Aᴴ * A = 1) (h : Complex.normSq (A 0 0) = 1 / 2) :
    Complex.normSq ((A * swapSides) 0 0) = 1 / 2 := by
  have ar := APFProc.Euler.row_facts A hA
  rw [(swap_entry0 A).1]
  linarith

/-- One run of the quarter-turn instrument at s, each branch steered on to a member near what is left of X. -/
theorem quarter_step {S : Type} {C : S → Set Chan} {s : S} {Q : M2} (hQ : Qᴴ * Q = 1) {m : ℕ} {wS : Fin m → ℝ} {α β : Fin m → ℂ}
    {sS : Fin m → S} {m' : ℕ} {wM : Fin m' → ℝ} {P : Fin m' → M2} {sM : Fin m' → S}
    (hwS : ∀ j, 0 ≤ wS j) (hwM : ∀ j, 0 ≤ wM j) (hsum : ∑ j, wS j + ∑ j, wM j = 1)
    (hα : ∀ j, ‖α j‖ = 1) (hβ : ∀ j, ‖β j‖ = 1) (hP : ∀ j, (P j)ᴴ * P j = 1)
    (hlaw : ∀ (ΨS : Fin m → Chan) (ΨM : Fin m' → Chan), (∀ j, ΨS j ∈ C (sS j)) → (∀ j, ΨM j ∈ C (sM j)) →
        (fun ρ => ∑ j, ((wS j : ℝ) : ℂ) • ΨS j (ad (D (α j) * Q * D (β j)) ρ) +
          ∑ j, ((wM j : ℝ) : ℂ) • ΨM j (ad (P j) ρ)) ∈ C s)
    (X : M2) (aS : Fin m → ℝ) (aM : Fin m' → ℝ)
    (hS : ∀ j, ∃ F ∈ C (sS j), NearC (aS j) F (ad (X * (D (α j) * Q * D (β j))ᴴ)))
    (hM : ∀ j, ∃ F ∈ C (sM j), NearC (aM j) F (ad (X * (P j)ᴴ))) :
    ∃ G ∈ C s, NearC (∑ j, wS j * aS j + ∑ j, wM j * aM j) G (ad X) := by
  choose ΨS hΨS hΨSn using hS
  choose ΨM hΨM hΨMn using hM
  refine ⟨_, hlaw ΨS ΨM hΨS hΨM, ?_⟩
  intro ρ hρ
  beta_reduce
  have hw : (∑ j, ((wS j : ℝ) : ℂ)) + ∑ j, ((wM j : ℝ) : ℂ) = 1 := by exact_mod_cast hsum
  have cS : ∀ j, ad (X * (D (α j) * Q * D (β j))ᴴ) (ad (D (α j) * Q * D (β j)) ρ) = ad X ρ :=
    fun j => unit_cancel _ _ _ (K_unitary _ _ _ (hα j) (hβ j) hQ)
  have cM : ∀ j, ad (X * (P j)ᴴ) (ad (P j) ρ) = ad X ρ :=
    fun j => unit_cancel _ _ _ (hP j)
  have ediff : (∑ j, ((wS j : ℝ) : ℂ) • ΨS j (ad (D (α j) * Q * D (β j)) ρ) +
      ∑ j, ((wM j : ℝ) : ℂ) • ΨM j (ad (P j) ρ)) - ad X ρ =
      ∑ j, ((wS j : ℝ) : ℂ) • (ΨS j (ad (D (α j) * Q * D (β j)) ρ) -
        ad (X * (D (α j) * Q * D (β j))ᴴ) (ad (D (α j) * Q * D (β j)) ρ)) +
      ∑ j, ((wM j : ℝ) : ℂ) • (ΨM j (ad (P j) ρ) - ad (X * (P j)ᴴ) (ad (P j) ρ)) := by
    simp_rw [cS, cM, smul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
    have h1 : ad X ρ = ((∑ j, ((wS j : ℝ) : ℂ)) + ∑ j, ((wM j : ℝ) : ℂ)) • ad X ρ := by rw [hw, one_smul]
    conv_lhs => rw [h1]
    rw [add_smul]; abel
  rw [ediff]
  have h1 := small_finsum Finset.univ (fun j => wS j * aS j) _
    (fun j _ => small_smul (wS j) (hwS j) (hΨSn j _ (small_ad _ (K_unitary _ _ _ (hα j) (hβ j) hQ) hρ)))
  have h2 := small_finsum Finset.univ (fun j => wM j * aM j) _
    (fun j _ => small_smul (wM j) (hwM j) (hΨMn j _ (small_ad _ (hP j) hρ)))
  exact small_add h1 h2

section Quarter

variable {S : Type} {C : S → Set Chan} (L : ProcLaws C)
include L

/-! ## 4. Under the laws: the quarter-turn instrument, retried -/

/-- If every set has members e-near the channels of a class P, and a class Pn of unitaries, kept by a turn about the
third axis taken first, is brought into P by one turn about the third axis and what is left after any success of
any balanced quarter-turn instrument, then every set has members near the channels of Pn, the error falling as
(1 - q) to the power of the retries. -/
theorem lift_approx (P Pn : M2 → Prop) (e : ℝ) (he : 0 ≤ e)
    (hP : ∀ s X, P X → ∃ F ∈ C s, NearC e F (ad X))
    (hPu : ∀ A, Pn A → Aᴴ * A = 1)
    (hPt : ∀ A, Pn A → ∀ c : ℂ, ‖c‖ = 1 → Pn (A * D c))
    (hPx : ∀ A, Pn A → Pn (A * swapSides))
    (hdec : ∀ Q : M2, Qᴴ * Q = 1 → Complex.normSq (Q 0 0) = 1 / 2 → Complex.normSq (Q 0 1) = 1 / 2 →
      ∀ A, Pn A → ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ α β : ℂ, ‖α‖ = 1 → (β = 1 ∨ β = -1) →
        P (A * D b * (D α * Q * D β)ᴴ)) :
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ s A, Pn A → ∃ F ∈ C s, NearC (e + 2 * (1 - L.q) ^ n + ε) F (ad A) := by
  intro n
  induction n with
  | zero =>
    intro ε hε s A hA
    refine ⟨fun ρ => ρ, L.id_mem s, ?_⟩
    have h := near_unitaries 1 A (by simp) (hPu A hA)
    rw [ad_one_eq] at h
    exact near_mono h (by rw [pow_zero]; linarith)
  | succ n ih =>
    intro ε hε s A hA
    obtain ⟨Q, hQ, h0, h1, mS, wS, α, β, sS, mM, wM, γ, Pm, sM, hwS, hwM, hq, hsum, hα, hβ, hγ, hPm, hlaw⟩ :=
      L.quarter s
    obtain ⟨b, hb, hPb⟩ := hdec Q hQ h0 h1 A hA
    have hXu : (A * D b)ᴴ * (A * D b) = 1 := APFProc.Euler.unitary_mul _ _ (hPu A hA) (D_unitary b hb)
    have hS : ∀ j, ∃ F ∈ C (sS j), NearC e F (ad (A * D b * (D (α j) * Q * D (β j))ᴴ)) :=
      fun j => hP _ _ (hPb (α j) (β j) (hα j) (hβ j))
    have hM : ∀ j, ∃ F ∈ C (sM j), NearC (e + 2 * (1 - L.q) ^ n + ε / 2) F (ad (A * D b * (Pm j)ᴴ)) := by
      intro j
      have hc := hPt A hA _ (norm_mul_unit _ _ hb (norm_star_unit _ (hγ j)))
      rcases miss_rem A b (γ j) (Pm j) (hPm j) with h | h
      · rw [h]; exact ih (ε / 2) (by linarith) (sM j) _ hc
      · rw [h]; exact ih (ε / 2) (by linarith) (sM j) _ (hPx _ hc)
    obtain ⟨G, hG, hGn⟩ := quarter_step hQ hwS hwM hsum hα (fun j => sign_norm _ (hβ j))
      (fun j => miss_unitary _ _ (hγ j) (hPm j)) hlaw (A * D b) _ _ hS hM
    obtain ⟨F, hF, hFn⟩ := pre_turn L s (A * D b) hXu _ G hG hGn (star b) (norm_star_unit _ hb) (ε / 2)
      (by linarith)
    have hXb : A * D b * D (star b) = A := by
      rw [Matrix.mul_assoc, D_mul, mul_star_unit b hb, D_one, Matrix.mul_one]
    rw [hXb] at hFn
    refine ⟨F, hF, near_mono hFn ?_⟩
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hq1 := q_le_one L s
    have hqp := L.q_pos
    have hpm : 0 ≤ (1 - L.q) ^ n := pow_nonneg (by linarith) n
    have hsM : ∑ j, wM j ≤ 1 - L.q := by linarith
    have k1 : (∑ j, wS j) * e + (∑ j, wM j) * e = e := by rw [← add_mul, hsum, one_mul]
    have k2 := mul_le_mul_of_nonneg_right hsM (show 0 ≤ 2 * (1 - L.q) ^ n + ε / 2 by linarith)
    have k3 := mul_le_mul_of_nonneg_right (show 1 - L.q ≤ 1 by linarith) (show 0 ≤ ε / 2 by linarith)
    rw [pow_succ]
    nlinarith

/-! ## 5. Under the laws: every unitary -/

/-- Under the laws: if every set has members e-near the channels of the unitaries whose first entry has squared
length one half, it has members near those of the unitaries with a nought in the first row. -/
theorem zero_entry_approx (e : ℝ) (he : 0 ≤ e)
    (hB : ∀ s X, Xᴴ * X = 1 → Complex.normSq (X 0 0) = 1 / 2 → ∃ F ∈ C s, NearC e F (ad X)) :
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ s A, Aᴴ * A = 1 → (A 0 0 = 0 ∨ A 0 1 = 0) →
      ∃ F ∈ C s, NearC (e + 2 * (1 - L.q) ^ n + ε) F (ad A) := by
  intro n ε hε s A hA hA0
  refine lift_approx L (fun X => Xᴴ * X = 1 ∧ Complex.normSq (X 0 0) = 1 / 2)
    (fun A => Aᴴ * A = 1 ∧ (A 0 0 = 0 ∨ A 0 1 = 0)) e he (fun s X h => hB s X h.1 h.2) (fun A h => h.1) ?_ ?_ ?_
    n ε hε s A ⟨hA, hA0⟩
  · intro A h c hc
    refine ⟨APFProc.Euler.unitary_mul _ _ h.1 (D_unitary c hc), ?_⟩
    rw [APFProc.Euler.entry_mul_D, entry01_mul_D]
    rcases h.2 with h0 | h0
    · exact Or.inl h0
    · right; rw [h0, zero_mul]
  · intro A h
    refine ⟨APFProc.Euler.unitary_mul _ _ h.1 swap_unitary, ?_⟩
    rw [(swap_entry0 A).1, (swap_entry0 A).2]
    exact h.2.symm
  · intro Q hQ h0 h1 A h
    refine ⟨1, by simp, fun α β hα hβ => ⟨rem_unitary A h.1 1 α β Q (by simp) hα (sign_norm β hβ) hQ, ?_⟩⟩
    rw [rem_form, APFProc.Euler.entry_mul_D]
    rcases h.2 with hz | hz
    · apply APFProc.Euler.half_of_zero A Q h.1 hz h1
      rw [Complex.normSq_eq_norm_sq, one_mul, norm_star, sign_norm β hβ, one_pow]
    · exact half_of_one_zero A Q h.1 hz h0 _

/-- Under the laws, every unitary whose first entry has squared length one half is in every set. -/
theorem balanced_in_every_set : ∀ s A, Aᴴ * A = 1 → Complex.normSq (A 0 0) = 1 / 2 → ad A ∈ C s := by
  have B : ∀ m : ℕ, ∀ η : ℝ, 0 < η → ∀ s A, Aᴴ * A = 1 → Complex.normSq (A 0 0) = 1 / 2 →
      ∃ F ∈ C s, NearC (2 * (1 - L.q / 2) ^ m + η) F (ad A) := by
    intro m
    induction m with
    | zero =>
      intro η hη s A hA _
      refine ⟨fun ρ => ρ, L.id_mem s, ?_⟩
      have h := near_unitaries 1 A (by simp) hA
      rw [ad_one_eq] at h
      exact near_mono h (by rw [pow_zero]; linarith)
    | succ m ih =>
      intro η hη s A hA hA0
      obtain ⟨Q, hQ, h0, h1, mS, wS, α, β, sS, mM, wM, γ, Pm, sM, hwS, hwM, hq, hsum, hα, hβ, hγ, hPm, hlaw⟩ :=
        L.quarter s
      have hq1 := q_le_one L s
      have hqp := L.q_pos
      -- the sign whose successes weigh at least half of q
      obtain ⟨σ, hσ, hWσ⟩ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
          L.q / 2 ≤ ∑ j, (if β j = σ then wS j else 0) := by
        have hne : (1 : ℂ) ≠ -1 := by norm_num
        have split : ∑ j, wS j = ∑ j, (if β j = 1 then wS j else 0) + ∑ j, (if β j = -1 then wS j else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rcases hβ j with h | h
          · rw [if_pos h, if_neg (by rw [h]; exact hne)]; ring
          · rw [if_neg (by rw [h]; exact hne.symm), if_pos h]; ring
        by_cases h : L.q / 2 ≤ ∑ j, (if β j = 1 then wS j else 0)
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨-1, Or.inr rfl, by linarith⟩
      obtain ⟨l, b1, b3, nl, nb1, nb3, e⟩ := APFProc.Euler.align A Q hA hQ (by rw [hA0, h0])
      have hb3 := norm_of_normSq b3 nb3
      have hl := norm_of_normSq l nl
      have hb1 := norm_of_normSq b1 nb1
      have hσn : ‖σ‖ = 1 := sign_norm σ hσ
      obtain ⟨b, hbdef⟩ : ∃ b : ℂ, b = σ * star b3 := ⟨_, rfl⟩
      have hb : ‖b‖ = 1 := by rw [hbdef]; exact norm_mul_unit _ _ hσn (norm_star_unit _ hb3)
      have hXu : (A * D b)ᴴ * (A * D b) = 1 := APFProc.Euler.unitary_mul _ _ hA (D_unitary b hb)
      -- what is left after a success
      have hrem : ∀ j, A * D b * (D (α j) * Q * D (β j))ᴴ =
          l • (D b1 * (Q * D (b3 * (b * star (β j))) * Qᴴ) * D (star (α j))) := by
        intro j
        rw [rem_form, e, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (D b3), D_mul]
      have good : ∀ j, β j = σ → b3 * (b * star (β j)) = 1 := by
        intro j hj
        rw [hj, hbdef]
        have h2 : σ * star σ = 1 := mul_star_unit σ hσn
        have h3 : b3 * star b3 = 1 := mul_star_unit b3 hb3
        linear_combination (σ * star σ) * h3 + h2
      have bad : ∀ j, β j ≠ σ → b3 * (b * star (β j)) = -1 := by
        intro j hj
        have h3 : b3 * star b3 = 1 := mul_star_unit b3 hb3
        rw [hbdef]
        rcases hσ with hs | hs <;> rcases hβ j with hb' | hb'
        · exact absurd (hb'.trans hs.symm) hj
        · rw [hs, hb']; simp only [star_neg, star_one]; linear_combination (-1 : ℂ) * h3
        · rw [hs, hb']; simp only [star_one]; linear_combination (-1 : ℂ) * h3
        · exact absurd (hb'.trans hs.symm) hj
      -- the members for each branch
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < η / 8 by linarith) (show 1 - L.q < 1 by linarith)
      have hpm0 : 0 ≤ 2 * (1 - L.q / 2) ^ m + η / 4 := by
        have : 0 ≤ (1 - L.q / 2) ^ m := pow_nonneg (by linarith) m
        linarith
      have hZero := zero_entry_approx L _ hpm0 (fun t X hX hX0 => ih (η / 4) (by linarith) t X hX hX0) n
        (η / 4) (by linarith)
      set E := 2 * (1 - L.q / 2) ^ m + 3 * η / 4 with hE
      have hS : ∀ j, ∃ F ∈ C (sS j), NearC (if β j = σ then 0 else E) F
          (ad (A * D b * (D (α j) * Q * D (β j))ᴴ)) := by
        intro j
        split_ifs with hj
        · refine ⟨_, turns_in_every_set L (sS j) (b1 * star (α j))
            (norm_mul_unit _ _ hb1 (norm_star_unit _ (hα j))), ?_⟩
          have h : A * D b * (D (α j) * Q * D (β j))ᴴ = l • D (b1 * star (α j)) := by
            rw [hrem j, good j hj, D_one, Matrix.mul_one, unitary_comm Q hQ, Matrix.mul_one, D_mul]
          rw [h, ad_smul l hl]
          intro ρ _
          rw [sub_self]; exact small_zero 0 le_rfl
        · have hz : (A * D b * (D (α j) * Q * D (β j))ᴴ) 0 0 = 0 := by
            rw [hrem j, bad j hj]
            obtain ⟨e1, -, -, -⟩ := APFProc.Euler.entries_DVD l b1 (star (α j)) (Q * D (-1) * Qᴴ)
            rw [e1, APFProc.Euler.flip_entry Q h0 h1, mul_zero]
          obtain ⟨F, hF, hFn⟩ := hZero (sS j) _
            (rem_unitary A hA b (α j) (β j) Q hb (hα j) (sign_norm _ (hβ j)) hQ) (Or.inl hz)
          refine ⟨F, hF, near_mono hFn ?_⟩
          rw [hE]; linarith
      have hM : ∀ j, ∃ F ∈ C (sM j), NearC E F (ad (A * D b * (Pm j)ᴴ)) := by
        intro j
        have hc : ‖b * star (γ j)‖ = 1 := norm_mul_unit _ _ hb (norm_star_unit _ (hγ j))
        have hAc := APFProc.Euler.unitary_mul _ _ hA (D_unitary _ hc)
        have hAc0 : Complex.normSq ((A * D (b * star (γ j))) 0 0) = 1 / 2 := by
          rw [APFProc.Euler.entry_mul_D]; exact hA0
        rcases miss_rem A b (γ j) (Pm j) (hPm j) with h | h
        · rw [h]
          obtain ⟨F, hF, hFn⟩ := ih (η / 4) (by linarith) (sM j) _ hAc hAc0
          exact ⟨F, hF, near_mono hFn (by rw [hE]; linarith)⟩
        · rw [h]
          obtain ⟨F, hF, hFn⟩ := ih (η / 4) (by linarith) (sM j) _
            (APFProc.Euler.unitary_mul _ _ hAc swap_unitary) (balanced_swap _ hAc hAc0)
          exact ⟨F, hF, near_mono hFn (by rw [hE]; linarith)⟩
      obtain ⟨G, hG, hGn⟩ := quarter_step hQ hwS hwM hsum hα (fun j => sign_norm _ (hβ j))
        (fun j => miss_unitary _ _ (hγ j) (hPm j)) hlaw (A * D b) _ (fun _ => E) hS hM
      obtain ⟨F, hF, hFn⟩ := pre_turn L s (A * D b) hXu _ G hG hGn (star b) (norm_star_unit _ hb) (η / 8)
        (by linarith)
      have hXb : A * D b * D (star b) = A := by
        rw [Matrix.mul_assoc, D_mul, mul_star_unit b hb, D_one, Matrix.mul_one]
      rw [hXb] at hFn
      refine ⟨F, hF, near_mono hFn ?_⟩
      have hite : ∑ j, wS j * (if β j = σ then 0 else E) =
          E * (∑ j, wS j - ∑ j, (if β j = σ then wS j else 0)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      rw [hite, ← Finset.sum_mul]
      have hE0 : 0 ≤ E := by rw [hE]; linarith
      have k1 : E * (∑ j, wS j - ∑ j, (if β j = σ then wS j else 0)) + (∑ j, wM j) * E =
          E * (1 - ∑ j, (if β j = σ then wS j else 0)) := by
        have : ∑ j, wM j = 1 - ∑ j, wS j := by linarith
        rw [this]; ring
      have k2 : E * (1 - ∑ j, (if β j = σ then wS j else 0)) ≤ E * (1 - L.q / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hE0
      have k3 := mul_le_mul_of_nonneg_right (show 1 - L.q / 2 ≤ 1 by linarith) (show 0 ≤ 3 * η / 4 by linarith)
      rw [k1, pow_succ]
      rw [hE] at k2
      nlinarith
  intro s A hA hA0
  apply L.closed
  intro δ hδ
  have hq1 := q_le_one L s
  have hqp := L.q_pos
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by linarith) (show 1 - L.q / 2 < 1 by linarith)
  obtain ⟨F, hF, hFn⟩ := B m (δ / 2) (by linarith) s A hA hA0
  exact ⟨F, hF, near_mono hFn (by linarith)⟩

/-- Under the laws, every unitary's channel is in every set. -/
theorem every_unitary_channel_in_every_set (s : S) (A : M2) (hA : Aᴴ * A = 1) : ad A ∈ C s := by
  have R := lift_approx L (fun X => Xᴴ * X = 1 ∧ Complex.normSq (X 0 0) = 1 / 2) (fun A => Aᴴ * A = 1) 0 le_rfl
    (fun s X h => ⟨ad X, balanced_in_every_set L s X h.1 h.2, fun ρ _ => by
      rw [sub_self]; exact small_zero 0 le_rfl⟩)
    (fun A h => h) (fun A hA c hc => APFProc.Euler.unitary_mul _ _ hA (D_unitary c hc))
    (fun A hA => APFProc.Euler.unitary_mul _ _ hA swap_unitary) ?_
  · apply L.closed
    intro δ hδ
    have hq1 := q_le_one L s
    have hqp := L.q_pos
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by linarith) (show 1 - L.q < 1 by linarith)
    obtain ⟨F, hF, hFn⟩ := R n (δ / 2) (by linarith) s A hA
    exact ⟨F, hF, near_mono hFn (by linarith)⟩
  · intro Q hQ hQ0 hQ1 A hA
    obtain ⟨b, nb, hb, hb'⟩ := APFProc.Euler.half A Q hA hQ0 hQ1
    have hbn := norm_of_normSq b nb
    refine ⟨b, hbn, fun α β hα hβ => ⟨rem_unitary A hA b α β Q hbn hα (sign_norm β hβ) hQ, ?_⟩⟩
    rw [rem_form, APFProc.Euler.entry_mul_D]
    rcases hβ with h | h
    · rw [h, star_one, mul_one]; exact hb
    · rw [h, star_neg, star_one, mul_neg, mul_one]; exact hb'

/-- So under the laws, every unitary's channel is approached in every set: for every nearness there is a member of
the set at s at least that near to it. -/
theorem every_unitary_channel_approached (s : S) (A : M2) (hA : Aᴴ * A = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ ∈ C s, NearC ε Φ (ad A) :=
  ⟨ad A, every_unitary_channel_in_every_set L s A hA, fun ρ _ => by
    rw [sub_self]; exact small_zero ε hε.le⟩

end Quarter

/-! ## 6. Realizable sets: what they approach meets the laws -/

theorem near_refl (δ : ℝ) (hδ : 0 ≤ δ) (Φ : Chan) : NearC δ Φ Φ := fun ρ _ => by
  rw [sub_self]; exact small_zero δ hδ

/-- Mixing over an instrument's branches keeps nearness, branch by branch. -/
theorem near_mix {n : ℕ} (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (K : Fin n → M2) (hK : ∀ j, (K j)ᴴ * K j = 1)
    (F G : Fin n → Chan) (a : Fin n → ℝ) (h : ∀ j, NearC (a j) (F j) (G j)) :
    NearC (∑ j, w j * a j) (fun ρ => ∑ j, ((w j : ℝ) : ℂ) • F j (ad (K j) ρ))
      (fun ρ => ∑ j, ((w j : ℝ) : ℂ) • G j (ad (K j) ρ)) := by
  intro ρ hρ
  beta_reduce
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact small_finsum Finset.univ _ _ (fun j _ => small_smul (w j) (hw j) (h j _ (small_ad _ (hK j) hρ)))

theorem near_add_chan {a b : ℝ} {F1 G1 F2 G2 : Chan} (h1 : NearC a F1 G1) (h2 : NearC b F2 G2) :
    NearC (a + b) (fun ρ => F1 ρ + F2 ρ) (fun ρ => G1 ρ + G2 ρ) := by
  intro ρ hρ
  have h := small_add (h1 ρ hρ) (h2 ρ hρ)
  beta_reduce
  rw [show F1 ρ + F2 ρ - (G1 ρ + G2 ρ) = (F1 ρ - G1 ρ) + (F2 ρ - G2 ρ) by abel]
  exact h

/-- If a family of sets meets the step laws, the channels its members approach meet all the laws. -/
theorem approached_meets_the_laws {S : Type} {R : S → Set Chan} (L : StepLaws R) :
    Nonempty (ProcLaws (Approached R)) := by
  refine ⟨{ id_mem := ?_, turn := ?_, q := L.q, q_pos := L.q_pos, quarter := ?_, closed := ?_ }⟩
  · intro s δ hδ
    exact ⟨fun ρ => ρ, L.id_mem s, near_refl δ hδ.le _⟩
  · intro s
    obtain ⟨n, w, u, j0, hw0, hws, hu, h0, h1, hfree, hturn⟩ := L.turn s
    refine ⟨n, w, u, j0, hw0, hws, hu, h0, h1, hfree, fun Ψ hΨ => ?_⟩
    intro δ hδ
    choose F hF hFn using fun j => hΨ j δ hδ
    refine ⟨_, hturn F hF, ?_⟩
    have h := near_mix w hw0 (fun j => D (u j)) (fun j => D_unitary _ (hu j)) F Ψ (fun _ => δ) hFn
    beta_reduce at h
    rw [← Finset.sum_mul, hws, one_mul] at h
    exact h
  · intro s
    obtain ⟨Q, hQ, h0, h1, m, wS, α, β, sS, m', wM, γ, P, sM, hwS, hwM, hq, hsum, hα, hβ, hγ, hP, hlaw⟩ :=
      L.quarter s
    refine ⟨Q, hQ, h0, h1, m, wS, α, β, sS, m', wM, γ, P, sM, hwS, hwM, hq, hsum, hα, hβ, hγ, hP,
      fun ΨS ΨM hS hM => ?_⟩
    intro δ hδ
    choose FS hFS hFSn using fun j => hS j δ hδ
    choose FM hFM hFMn using fun j => hM j δ hδ
    refine ⟨_, hlaw FS FM hFS hFM, ?_⟩
    have h1' := near_mix wS hwS (fun j => D (α j) * Q * D (β j))
      (fun j => K_unitary _ _ _ (hα j) (sign_norm _ (hβ j)) hQ) FS ΨS (fun _ => δ) hFSn
    have h2' := near_mix wM hwM P (fun j => miss_unitary _ _ (hγ j) (hP j)) FM ΨM (fun _ => δ) hFMn
    have h := near_add_chan h1' h2'
    beta_reduce at h
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hsum, one_mul] at h
    exact h
  · intro s Φ hΦ δ hδ
    obtain ⟨Ψ, hΨ, hΨn⟩ := hΦ (δ / 2) (by linarith)
    obtain ⟨Ψ', hΨ', hΨ'n⟩ := hΨ (δ / 2) (by linarith)
    exact ⟨Ψ', hΨ', near_mono (near_trans hΨ'n hΨn) (by linarith)⟩

/-- So for any family of sets of realizable channels that meets the step laws, every unitary is approached by its
own members: for every situation s, every unitary A and every ε above nought, some member of the set at s is ε-near
A's channel. -/
theorem every_unitary_approached_by_members {S : Type} {R : S → Set Chan} (L : StepLaws R) (s : S) (A : M2)
    (hA : Aᴴ * A = 1) (ε : ℝ) (hε : 0 < ε) : ∃ Ψ ∈ R s, NearC ε Ψ (ad A) := by
  obtain ⟨L'⟩ := approached_meets_the_laws L
  exact every_unitary_channel_in_every_set L' s A hA ε hε

end APFProc.Channels

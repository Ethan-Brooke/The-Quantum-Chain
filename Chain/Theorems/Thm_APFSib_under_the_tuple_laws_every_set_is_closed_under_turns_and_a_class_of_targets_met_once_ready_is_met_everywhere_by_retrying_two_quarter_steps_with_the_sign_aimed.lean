/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_under_the_tuple_laws_every_set_is_closed_under_turns_and_a_class_of_targets_met_once_ready_is_met_everywhere_by_retrying_two_quarter_steps_with_the_sign_aimed
title: Under the tuple laws every set is closed under turns about the third axis; and a class of targets, kept when
 target and map are turned by any unitary, that is met once ready is met everywhere, by retrying two quarter steps with
 the sign aimed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:51 Pacific: "review complete chreck it out and continue". This
 seat's coordination NOTE (15:55), piece M2. The builder's MSG_254 (20:03), item 3, asking for conjugation by every
 unitary, and this seat's MSG_257 (20:17), which gives why that form is not taken and what replaces it. The tuple
 laws Def and the M1 Thm (this seat); the effect side's turn_closed (row 149), whose proof section 1 repeats outcome by
 outcome.
status: PROVED, from the Defs and the files named.
statement: in words. Throughout, B meets the tuple laws, and "a member at s at error a for the target E at the map K"
 means a member F at s with every outcome's Kᴴ (E o - F o) K Small to a.
 1. (tup_turn_closed) Every set is closed under every turn about the third axis, outcome by outcome.
 2. (near_turn_prior) A turn first costs nothing: a member at error a for the target and map both turned by D t gives
    one at error a for the target and map themselves.
 3. (near_quarter_step) One quarter step: members at each branch's end, at errors a and b for the target and map turned
    by the branch's unitary, give a member at s at the weighted sum of the errors.
 4. (bal_one) For every unitary V and balanced Q there is a turn t such that, for every α and either sign β, the
    remainder V (D α Q D β D t)ᴴ is balanced.
 5. (bal_two) For a balanced remainder R and a balanced Q, and an aimed sign, there is a turn t such that, for every α,
    the remainder R (D α Q D β D t)ᴴ on the aimed sign is diagonal (its corner off the diagonal is nought).
 6. (aim_sign) One of the two signs of a quarter step's successes carries at least half of the bound q on their weight.
 7. (rotation_by_retry) Take a class of pairs of a target and a map, kept when both are turned by a unitary; a ready
    part, kept by diagonal unitaries, to which some unitary brings each pair; and an error and a crude bound, each
    kept when the map is turned by a unitary. If every ready pair has a member at its error at every situation, and
    every pair one at its crude bound, then every pair has one at its error plus any ε above nought, at every
    situation. A round is a turn, a quarter step, a turn and a quarter step; it finishes with weight at least q²/2, and
    a miss or the other sign starts a new round.
note: This replaces M2 as first drawn (closure of every member under every unitary), which this seat could not derive:
 the quarter law's branches end at other situations. For M3 the class is the POVMs with any map, ready means split
 exactly along the third axis (the step) or read in the map's singular basis (the leaf), the error is a multiple of the
 map's determinant, and the crude bound a multiple of its size. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_labelled_trees_of_instruments_of_the_four_shapes_meet_the_tuple_laws_and_a_weak_law_and_the_tuples_a_family_comes_near_meet_the_laws_with_closure_and_keep_its_weak_law

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Steering3 ComplexConjugate

namespace APFSib.Tuple

/-! ## 1. One situation's turn instrument, on tuples -/

section Turn

variable {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} {s : S} (T : TupTurnAt B s)
include T

theorem tt_sum_ite (a b : ℝ) :
    ∑ j, T.w j * (if j = T.j0 then a else b) = T.w T.j0 * a + (1 - T.w T.j0) * b := by
  have h : ∀ j, T.w j * (if j = T.j0 then a else b) = T.w j * b + (if j = T.j0 then T.w j * (a - b) else 0) := by
    intro j; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, ← Finset.sum_mul, T.w_sum,
    Finset.sum_ite_eq' Finset.univ T.j0 (fun j => T.w j * (a - b))]
  simp only [Finset.mem_univ, if_true]; ring

theorem tt_attempt (G : Fin k → M2) (β : ℝ)
    (hfall : ∀ r : ℂ, ‖r‖ = 1 → ∃ F ∈ B s, ∀ o, Small β (F o - (D r)ᴴ * G o * D r)) :
    ∀ (m : ℕ) (δg : ℝ) (r : ℂ), ‖r‖ = 1 →
      (∃ F ∈ B s, ∀ o, Small δg (F o - (D (r * star (T.u T.j0) ^ m))ᴴ * G o * D (r * star (T.u T.j0) ^ m))) →
      ∃ F ∈ B s, ∀ o, Small (T.w T.j0 ^ m * δg + (1 - T.w T.j0 ^ m) * β) (F o - (D r)ᴴ * G o * D r) := by
  intro m
  induction m with
  | zero =>
    intro δg r _ hgood
    simpa using hgood
  | succ m ih =>
    intro δg r hr hgood
    have hu0 := T.u_unit T.j0
    have hr' : ‖r * star (T.u T.j0)‖ = 1 := norm_mul_unit _ _ hr (norm_star_unit _ hu0)
    have hgood' : ∃ F ∈ B s, ∀ o, Small δg (F o - (D (r * star (T.u T.j0) * star (T.u T.j0) ^ m))ᴴ * G o *
        D (r * star (T.u T.j0) * star (T.u T.j0) ^ m)) := by
      have e : r * star (T.u T.j0) * star (T.u T.j0) ^ m = r * star (T.u T.j0) ^ (m + 1) := by ring
      rw [e]; exact hgood
    have h0 := ih δg (r * star (T.u T.j0)) hr' hgood'
    set e0 := T.w T.j0 ^ m * δg + (1 - T.w T.j0 ^ m) * β with he0
    have hex : ∀ j, ∃ F ∈ B s, ∀ o, Small (if j = T.j0 then e0 else β)
        (F o - (D (r * star (T.u j)))ᴴ * G o * D (r * star (T.u j))) := by
      intro j
      split_ifs with hj
      · subst hj; exact h0
      · exact hfall _ (norm_mul_unit _ _ hr (norm_star_unit _ (T.u_unit j)))
    choose F hFB hFs using hex
    refine ⟨_, T.turn F hFB, fun o => ?_⟩
    have ediff : (∑ j, ((T.w j : ℝ) : ℂ) • ((D (T.u j))ᴴ * F j o * D (T.u j))) - (D r)ᴴ * G o * D r =
        ∑ j, ((T.w j : ℝ) : ℂ) • ((D (T.u j))ᴴ * (F j o - (D (r * star (T.u j)))ᴴ * G o * D (r * star (T.u j))) *
          D (T.u j)) := by
      have hs : ∀ j, (D (T.u j))ᴴ * (F j o - (D (r * star (T.u j)))ᴴ * G o * D (r * star (T.u j))) * D (T.u j) =
          (D (T.u j))ᴴ * F j o * D (T.u j) - (D r)ᴴ * G o * D r := by
        intro j
        rw [Matrix.mul_sub, Matrix.sub_mul, ← G_shift (G o) (T.u j) r (T.u_unit j)]
      simp_rw [hs, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hw : (∑ j, ((T.w j : ℝ) : ℂ)) = 1 := by exact_mod_cast T.w_sum
      rw [hw, one_smul]
    show Small _ ((∑ j, ((T.w j : ℝ) : ℂ) • ((D (T.u j))ᴴ * F j o * D (T.u j))) - (D r)ᴴ * G o * D r)
    rw [ediff]
    have hsm := small_finsum Finset.univ (fun j => T.w j * (if j = T.j0 then e0 else β)) _
      (fun j _ => small_smul (T.w j) (T.w_nonneg j)
        (small_conj (D (T.u j)) (D_unitary _ (T.u_unit j)) (hFs j o)))
    refine small_mono hsm (le_of_eq ?_)
    rw [tt_sum_ite T e0 β, he0]; ring

end Turn

/-! ## 2. Under the laws, every set is closed under every turn about the third axis -/

/-- For a family meeting the tuple laws, every set is closed under every turn about the third axis, outcome by
outcome. -/
theorem tup_turn_closed {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupLaws B) (s : S) (G : Fin k → M2)
    (hG : G ∈ B s) (r : ℂ) (hr : ‖r‖ = 1) : (fun o => (D r)ᴴ * G o * D r) ∈ B s := by
  have T := L.turnAt s
  apply L.closed
  intro δ hδ
  have hu0 := T.u_unit T.j0
  have hw0 := T.w0_pos
  obtain ⟨K, hK⟩ := uniform_powers (T.u T.j0) hu0 (T.u0_free) (δ / 4) (by linarith)
  set c := T.w T.j0 ^ K with hc
  have hc0 : 0 < c := pow_pos hw0 K
  have hw01 : T.w T.j0 ≤ 1 := T.w0_lt.le
  have hGs := L.bnd s G hG
  have retry : ∀ m : ℕ, ∀ r' : ℂ, ‖r'‖ = 1 →
      ∃ F ∈ B s, ∀ o, Small (2 * (δ / 4) + 2 * (1 - c) ^ m) (F o - (D r')ᴴ * G o * D r') := by
    intro m
    induction m with
    | zero =>
      intro r' hr'
      refine ⟨G, hG, fun o => ?_⟩
      have h2 := small_add (hGs o) (small_neg (small_conj _ (D_unitary r' hr') (hGs o)))
      rw [← sub_eq_add_neg] at h2
      exact small_mono h2 (by rw [pow_zero]; linarith)
    | succ m ih =>
      intro r' hr'
      obtain ⟨j, hjK, hj⟩ := hK r' hr'
      have hq : ‖r' * star (T.u T.j0) ^ j‖ = 1 := by
        rw [norm_mul, norm_pow, norm_star, hu0, one_pow, mul_one, hr']
      have hq1 : ‖r' * star (T.u T.j0) ^ j - 1‖ = ‖r' - T.u T.j0 ^ j‖ := by
        have : r' * star (T.u T.j0) ^ j - 1 = (r' - T.u T.j0 ^ j) * star (T.u T.j0) ^ j := by
          have h1 : T.u T.j0 ^ j * star (T.u T.j0) ^ j = 1 := by
            rw [← mul_pow, mul_comm, star_mul_self_unit _ hu0, one_pow]
          linear_combination (1 : ℂ) * h1
        rw [this, norm_mul, norm_pow, norm_star, hu0, one_pow, mul_one]
      have hgood : ∃ F ∈ B s, ∀ o, Small (2 * (δ / 4))
          (F o - (D (r' * star (T.u T.j0) ^ j))ᴴ * G o * D (r' * star (T.u T.j0) ^ j)) := by
        refine ⟨G, hG, fun o => small_sub_comm (small_mono (G_near (G o) (hGs o) _ hq) ?_)⟩
        rw [hq1]; linarith
      obtain ⟨F, hF, hFs⟩ := tt_attempt T G _ ih j _ r' hr' hgood
      refine ⟨F, hF, fun o => small_mono (hFs o) ?_⟩
      have hwk : c ≤ T.w T.j0 ^ j := pow_le_pow_of_le_one hw0.le hw01 hjK
      have hwk1 : T.w T.j0 ^ j ≤ 1 := pow_le_one₀ hw0.le hw01
      have hpm : 0 ≤ (1 - c) ^ m := pow_nonneg (by nlinarith [pow_le_one₀ (n := K) hw0.le hw01]) m
      rw [pow_succ]
      nlinarith
  have hc1 : c ≤ 1 := pow_le_one₀ hw0.le hw01
  have hlt : 1 - c < 1 := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by linarith) (show 1 - c < 1 from hlt)
  obtain ⟨F, hF, hFs⟩ := retry m r hr
  exact ⟨F, hF, fun o => small_mono (hFs o) (by linarith)⟩


theorem unitary_comm' {M : M2} (h : Mᴴ * M = 1) : M * Mᴴ = 1 := mul_eq_one_comm.mp h

theorem conj_sandwich (M K X : M2) : Kᴴ * (Mᴴ * X * M) * K = (M * K)ᴴ * X * (M * K) := by
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem conj_target (M K X : M2) (hM : Mᴴ * M = 1) : Kᴴ * X * K = (M * K)ᴴ * (M * X * Mᴴ) * (M * K) := by
  rw [Matrix.conjTranspose_mul]
  calc Kᴴ * X * K = Kᴴ * ((Mᴴ * M) * X * (Mᴴ * M)) * K := by rw [hM, Matrix.one_mul, Matrix.mul_one]
    _ = Kᴴ * Mᴴ * (M * X * Mᴴ) * (M * K) := by simp only [Matrix.mul_assoc]

/-- The error at K of a member conjugated back by a unitary is the error at M K of the member against the target
conjugated by M. -/
theorem conj_error (M K X F : M2) (hM : Mᴴ * M = 1) :
    Kᴴ * (X - Mᴴ * F * M) * K = (M * K)ᴴ * (M * X * Mᴴ - F) * (M * K) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, conj_target M K X hM, conj_sandwich]

theorem diag_of_unitary {Y : M2} (h : Yᴴ * Y = 1) (h01 : Y 0 1 = 0) : Y 1 0 = 0 := by
  have h2 := unitary_comm' h
  have r0 : Complex.normSq (Y 0 0) + Complex.normSq (Y 0 1) = 1 := by
    have := congrFun (congrFun h2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj] at this
    exact_mod_cast this
  have c0 : Complex.normSq (Y 0 0) + Complex.normSq (Y 1 0) = 1 := by
    have e : (starRingEnd ℂ) (Y 0 0) * Y 0 0 + (starRingEnd ℂ) (Y 1 0) * Y 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
    rw [mul_comm ((starRingEnd ℂ) (Y 0 0)), mul_comm ((starRingEnd ℂ) (Y 1 0)), Complex.mul_conj,
      Complex.mul_conj] at e
    exact_mod_cast e
  rw [h01, map_zero, add_zero] at r0
  have : Complex.normSq (Y 1 0) = 0 := by linarith
  exact Complex.normSq_eq_zero.mp this

section Steps

variable {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)}

/-- A turn first: if a member at s is near the target turned by D t, at the map turned by D t, then a member at s
is as near the target itself. -/
theorem near_turn_prior (L : TupLaws B) (s : S) (E : Fin k → M2) (K : M2) (a : ℝ) (t : ℂ) (ht : ‖t‖ = 1)
    (h : ∃ F ∈ B s, ∀ o, Small a ((D t * K)ᴴ * (D t * E o * (D t)ᴴ - F o) * (D t * K))) :
    ∃ F ∈ B s, ∀ o, Small a (Kᴴ * (E o - F o) * K) := by
  obtain ⟨F, hF, hFs⟩ := h
  refine ⟨fun o => (D t)ᴴ * F o * D t, tup_turn_closed L s F hF t ht, fun o => ?_⟩
  rw [conj_error (D t) K (E o) (F o) (D_unitary t ht)]
  exact hFs o

/-- One quarter step: members near the target conjugated by each branch's unitary, at each branch's end, give a
member at s near the target, with the error weighted by the branches. -/
theorem near_quarter_step (s : S) (Q : M2) {m m' : ℕ} (wS : Fin m → ℝ) (α β : Fin m → ℂ) (sS : Fin m → S)
    (wM : Fin m' → ℝ) (Wm : Fin m' → M2) (sM : Fin m' → S) (hwS : ∀ j, 0 ≤ wS j) (hwM : ∀ j, 0 ≤ wM j)
    (hsum : ∑ j, wS j + ∑ j, wM j = 1) (hSu : ∀ j, (D (α j) * Q * D (β j))ᴴ * (D (α j) * Q * D (β j)) = 1)
    (hγ : ∀ j, (Wm j)ᴴ * Wm j = 1)
    (hcomb : ∀ (GS : Fin m → (Fin k → M2)) (GM : Fin m' → (Fin k → M2)), (∀ j, GS j ∈ B (sS j)) →
      (∀ j, GM j ∈ B (sM j)) →
      (fun o => ∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q * D (β j))ᴴ * GS j o * (D (α j) * Q * D (β j))) +
        ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j)ᴴ * GM j o * Wm j)) ∈ B s)
    (E : Fin k → M2) (K : M2) (a : Fin m → ℝ) (b : Fin m' → ℝ)
    (hS : ∀ j, ∃ F ∈ B (sS j), ∀ o, Small (a j) (((D (α j) * Q * D (β j)) * K)ᴴ *
      ((D (α j) * Q * D (β j)) * E o * (D (α j) * Q * D (β j))ᴴ - F o) * ((D (α j) * Q * D (β j)) * K)))
    (hM : ∀ j, ∃ F ∈ B (sM j), ∀ o, Small (b j) ((Wm j * K)ᴴ * (Wm j * E o * (Wm j)ᴴ - F o) * (Wm j * K))) :
    ∃ F ∈ B s, ∀ o, Small (∑ j, wS j * a j + ∑ j, wM j * b j) (Kᴴ * (E o - F o) * K) := by
  choose FS hFS hFSs using hS
  choose FM hFM hFMs using hM
  refine ⟨_, hcomb FS FM hFS hFM, fun o => ?_⟩
  set MS := fun j => D (α j) * Q * D (β j) with hMS
  have hE : E o = ∑ j, ((wS j : ℝ) : ℂ) • E o + ∑ j, ((wM j : ℝ) : ℂ) • E o := by
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]
    have : (∑ j, ((wS j : ℝ) : ℂ)) + ∑ j, ((wM j : ℝ) : ℂ) = 1 := by exact_mod_cast hsum
    rw [this, one_smul]
  have e : Kᴴ * (E o - (∑ j, ((wS j : ℝ) : ℂ) • ((MS j)ᴴ * FS j o * MS j) +
      ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j)ᴴ * FM j o * Wm j))) * K =
      ∑ j, ((wS j : ℝ) : ℂ) • ((MS j * K)ᴴ * (MS j * E o * (MS j)ᴴ - FS j o) * (MS j * K)) +
      ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j * K)ᴴ * (Wm j * E o * (Wm j)ᴴ - FM j o) * (Wm j * K)) := by
    conv_lhs => rw [hE]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← smul_sub, Matrix.mul_smul, Matrix.smul_mul, conj_error (MS j) K (E o) (FS j o) (hSu j)]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← smul_sub, Matrix.mul_smul, Matrix.smul_mul, conj_error (Wm j) K (E o) (FM j o) (hγ j)]
  show Small _ (Kᴴ * (E o - (∑ j, ((wS j : ℝ) : ℂ) • ((MS j)ᴴ * FS j o * MS j) +
      ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j)ᴴ * FM j o * Wm j))) * K)
  rw [e]
  exact small_add (small_finsum _ _ _ (fun j _ => small_smul (wS j) (hwS j) (hFSs j o)))
    (small_finsum _ _ _ (fun j _ => small_smul (wM j) (hwM j) (hFMs j o)))

end Steps



theorem D_mul_row0 (a : ℂ) (X : M2) (j : Fin 2) : (D a * X) 0 j = X 0 j := by
  simp [D, Matrix.mul_apply, Fin.sum_univ_two]

theorem D_mul_row1 (a : ℂ) (X : M2) (j : Fin 2) : (D a * X) 1 j = a * X 1 j := by
  simp [D, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_D_col0 (b : ℂ) (X : M2) (i : Fin 2) : (X * D b) i 0 = X i 0 := by
  simp [D, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_D_col1 (b : ℂ) (X : M2) (i : Fin 2) : (X * D b) i 1 = X i 1 * b := by
  simp [D, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_ct_apply (V M : M2) (i j : Fin 2) : (V * Mᴴ) i j = V i 0 * conj (M j 0) + V i 1 * conj (M j 1) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem corner_one (V Q : M2) (t α β : ℂ) :
    (V * (D α * Q * D β * D t)ᴴ) 0 0 = V 0 0 * conj (Q 0 0) + V 0 1 * conj (Q 0 1 * β * t) := by
  rw [mul_ct_apply, mul_D_col0, mul_D_col0, D_mul_row0, mul_D_col1, mul_D_col1, D_mul_row0]

theorem corner_two (R Q : M2) (t α β : ℂ) :
    (R * (D α * Q * D β * D t)ᴴ) 0 1 = R 0 0 * conj (α * Q 1 0) + R 0 1 * conj (α * Q 1 1 * β * t) := by
  rw [mul_ct_apply, mul_D_col0, mul_D_col0, D_mul_row1, mul_D_col1, mul_D_col1, D_mul_row1]

theorem row_zero_norm (V : M2) (hV : V * Vᴴ = 1) : Complex.normSq (V 0 0) + Complex.normSq (V 0 1) = 1 := by
  have e : V 0 0 * conj (V 0 0) + V 0 1 * conj (V 0 1) = 1 := by
    have := congrFun (congrFun hV 0) 0
    rw [mul_ct_apply] at this; simpa using this
  rw [Complex.mul_conj, Complex.mul_conj] at e
  exact_mod_cast e

/-- After a chosen turn and a quarter step, the remainder of a unitary is balanced, for either sign. -/
theorem bal_one (V Q : M2) (hV : V * Vᴴ = 1) (h00 : Complex.normSq (Q 0 0) = 1 / 2)
    (h01 : Complex.normSq (Q 0 1) = 1 / 2) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ α β : ℂ, (β = 1 ∨ β = -1) →
      Complex.normSq ((V * (D α * Q * D β * D t)ᴴ) 0 0) = 1 / 2 := by
  set c := V 0 0 * conj (Q 0 0) * conj (V 0 1) * Q 0 1 with hc
  have hrow := row_zero_norm V hV
  obtain ⟨t, ht, hre⟩ : ∃ t : ℂ, ‖t‖ = 1 ∧ (c * t).re = 0 := by
    by_cases h0 : c = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨Complex.I * conj c / (‖c‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_conj, one_mul, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.mpr h0)]
      · have e : c * (Complex.I * conj c / (‖c‖ : ℂ)) = Complex.I * ((Complex.normSq c / ‖c‖ : ℝ) : ℂ) := by
          rw [mul_div_assoc', ← mul_assoc, mul_comm c, mul_assoc, Complex.mul_conj]; push_cast; ring
        rw [e]; simp [Complex.mul_re]
  refine ⟨t, ht, fun α β hβ => ?_⟩
  rw [corner_one V Q t α β]
  have hnt : Complex.normSq t = 1 := by rw [Complex.normSq_eq_norm_sq, ht]; norm_num
  have hnb : Complex.normSq β = 1 := by rcases hβ with rfl | rfl <;> simp
  have hcb : conj β = β := by rcases hβ with rfl | rfl <;> simp
  rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_conj,
    Complex.normSq_mul, Complex.normSq_mul, h00, h01, hnt, hnb]
  have hcross : (V 0 0 * conj (Q 0 0) * conj (V 0 1 * conj (Q 0 1 * β * t))).re = β.re * (c * t).re := by
    have : V 0 0 * conj (Q 0 0) * conj (V 0 1 * conj (Q 0 1 * β * t)) = β * (c * t) := by
      rw [hc]; simp only [map_mul, Complex.conj_conj, hcb]; ring
    rw [this]
    rcases hβ with rfl | rfl <;> simp
  rw [hcross, hre, mul_zero, mul_zero, add_zero]
  linarith

/-- After a balanced remainder, a chosen turn and a quarter step on the aimed sign leave a remainder whose corner
off the diagonal is nought. -/
theorem bal_two (R Q : M2) (hR : Complex.normSq (R 0 0) = Complex.normSq (R 0 1)) (hR1 : R 0 1 ≠ 0)
    (hQ : Complex.normSq (Q 1 0) = Complex.normSq (Q 1 1)) (hQ1 : Q 1 1 ≠ 0) (βs : ℂ) (hβs : βs = 1 ∨ βs = -1) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ α : ℂ, (R * (D α * Q * D βs * D t)ᴴ) 0 1 = 0 := by
  have hβ2 : βs * βs = 1 := by rcases hβs with rfl | rfl <;> norm_num
  have hcb : conj βs = βs := by rcases hβs with rfl | rfl <;> simp
  set t := -(conj (R 0 0) * Q 1 0 * βs / (conj (R 0 1) * Q 1 1)) with htdef
  refine ⟨t, ?_, fun α => ?_⟩
  · have hb : ‖βs‖ = 1 := by rcases hβs with rfl | rfl <;> simp
    have h1 : ‖R 0 0‖ = ‖R 0 1‖ := by
      have := hR; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have h2 : ‖Q 1 0‖ = ‖Q 1 1‖ := by
      have := hQ; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    rw [htdef, norm_neg, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hb, mul_one,
      h1, h2, div_self]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hR1) (norm_ne_zero_iff.mpr hQ1)
  · rw [corner_two R Q t α βs]
    have hct : conj t = -(R 0 0 * conj (Q 1 0) * βs / (R 0 1 * conj (Q 1 1))) := by
      rw [htdef, map_neg, map_div₀, map_mul, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, hcb]
    simp only [map_mul]
    rw [hcb, hct]
    have hd' : R 0 1 * conj (Q 1 1) ≠ 0 := mul_ne_zero hR1 ((map_ne_zero _).mpr hQ1)
    have key := mul_div_cancel₀ (R 0 0 * conj (Q 1 0) * βs) hd'
    linear_combination (-(conj α * R 0 0 * conj (Q 1 0))) * hβ2 + (-(conj α * βs)) * key


theorem conj_conj_mul (W V X : M2) : W * (V * X * Vᴴ) * Wᴴ = (W * V) * X * (W * V)ᴴ := by
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem col_norms (Q : M2) (hQ : Qᴴ * Q = 1) :
    Complex.normSq (Q 0 0) + Complex.normSq (Q 1 0) = 1 ∧ Complex.normSq (Q 0 1) + Complex.normSq (Q 1 1) = 1 := by
  have e0 : conj (Q 0 0) * Q 0 0 + conj (Q 1 0) * Q 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 0) 0
  have e1 : conj (Q 0 1) * Q 0 1 + conj (Q 1 1) * Q 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 1) 1
  rw [mul_comm (conj (Q 0 0)), mul_comm (conj (Q 1 0)), Complex.mul_conj, Complex.mul_conj] at e0
  rw [mul_comm (conj (Q 0 1)), mul_comm (conj (Q 1 1)), Complex.mul_conj, Complex.mul_conj] at e1
  exact ⟨by exact_mod_cast e0, by exact_mod_cast e1⟩

section Retry

variable {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)}

theorem q_le_one_tup (L : TupLaws B) (s : S) : L.q ≤ 1 := by
  obtain ⟨Q, -, -, -, m, wS, α, β, sS, m', wM, Wm, sM, hwS, hwM, hq, hsum, -⟩ := L.quarter s
  have : 0 ≤ ∑ j, wM j := Finset.sum_nonneg (fun j _ => hwM j)
  linarith

theorem unitary_mul' {M N : M2} (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) : (M * N)ᴴ * (M * N) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc Nᴴ * Mᴴ * (M * N) = Nᴴ * (Mᴴ * M) * N := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hM, Matrix.mul_one, hN]

/-- The aimed sign: one of the two signs of a quarter step's successes carries at least half of the bound on their
weight. -/
theorem aim_sign {m : ℕ} (wS : Fin m → ℝ) (β : Fin m → ℂ) (hβ : ∀ j, β j = 1 ∨ β j = -1) (q : ℝ)
    (hq : q ≤ ∑ j, wS j) : ∃ βs : ℂ, (βs = 1 ∨ βs = -1) ∧ q / 2 ≤ ∑ j, (if β j = βs then wS j else 0) := by
  have hsplit : ∑ j, wS j = ∑ j, (if β j = 1 then wS j else 0) + ∑ j, (if β j = -1 then wS j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases hβ j with h | h <;> rw [h] <;> norm_num
  by_cases h : q / 2 ≤ ∑ j, (if β j = 1 then wS j else 0)
  · exact ⟨1, Or.inl rfl, h⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

/-- The rotation by retry. Take a class of targets with maps, kept when both are turned by a unitary, and a ready
part of it, kept by diagonal unitaries, to which a unitary brings each target. Take an error and a crude bound, each
kept when the map is turned by a unitary. If every ready target is met at its error at every situation, and every
target at the crude bound, then every target is met at its error plus any ε above nought, at every situation. -/
theorem rotation_by_retry (L : TupLaws B) (T Rd : (Fin k → M2) → M2 → Prop) (e C : M2 → ℝ)
    (hT : ∀ E K W, T E K → Wᴴ * W = 1 → T (fun o => W * E o * Wᴴ) (W * K))
    (hRd : ∀ E K W, Rd E K → Wᴴ * W = 1 → W 0 1 = 0 → Rd (fun o => W * E o * Wᴴ) (W * K))
    (hready : ∀ E K, T E K → ∃ V : M2, Vᴴ * V = 1 ∧ Rd (fun o => V * E o * Vᴴ) (V * K))
    (he : ∀ K W, Wᴴ * W = 1 → e (W * K) = e K) (hC : ∀ K W, Wᴴ * W = 1 → C (W * K) = C K)
    (hfin : ∀ s E K, T E K → Rd E K → ∃ F ∈ B s, ∀ o, Small (e K) (Kᴴ * (E o - F o) * K))
    (hcrude : ∀ s E K, T E K → ∃ F ∈ B s, ∀ o, Small (C K) (Kᴴ * (E o - F o) * K))
    (s : S) (E : Fin k → M2) (K : M2) (hTE : T E K) (ε : ℝ) (hε : 0 < ε) :
    ∃ F ∈ B s, ∀ o, Small (e K + ε) (Kᴴ * (E o - F o) * K) := by
  have hq0 := L.q_pos
  have hq1 := q_le_one_tup L s
  set ρ := 1 - L.q * L.q / 2 with hρ
  have hρ0 : 0 ≤ ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  have claim : ∀ n : ℕ, ∀ s E K, T E K →
      ∃ F ∈ B s, ∀ o, Small (e K + ρ ^ n * |C K - e K|) (Kᴴ * (E o - F o) * K) := by
    intro n
    induction n with
    | zero =>
      intro s E K hTE
      obtain ⟨F, hF, hFs⟩ := hcrude s E K hTE
      exact ⟨F, hF, fun o => small_mono (hFs o) (by rw [pow_zero, one_mul]; linarith [le_abs_self (C K - e K)])⟩
    | succ n ih =>
      intro s E K hTE
      have hX : 0 ≤ |C K - e K| := abs_nonneg _
      have hρn : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
      set A := e K + ρ ^ n * |C K - e K| with hA
      obtain ⟨V, hV, hRV⟩ := hready E K hTE
      obtain ⟨Q, hQ, h00, h01, m, wS, α, β, sS, m', wM, Wm, sM, hwS, hwM, hqS, hsum, hα, hβ, hγ, hcomb⟩ :=
        L.quarter s
      obtain ⟨t, ht, hbal⟩ := bal_one V Q (unitary_comm' hV) h00 h01
      have hDt := D_unitary t ht
      have hMu : ∀ j, (D (α j) * Q * D (β j))ᴴ * (D (α j) * Q * D (β j)) = 1 := fun j =>
        unitary_DQD _ _ _ (D_unitary _ (hα j)) hQ (D_unitary _ (sign_unit _ (hβ j)))
      have hTt : T (fun o => D t * E o * (D t)ᴴ) (D t * K) := hT E K (D t) hTE hDt
      -- the misses at the first step: a new round
      have hmiss : ∀ j, ∃ F ∈ B (sM j), ∀ o, Small A ((Wm j * (D t * K))ᴴ *
          (Wm j * (D t * E o * (D t)ᴴ) * (Wm j)ᴴ - F o) * (Wm j * (D t * K))) := by
        intro j
        obtain ⟨F, hF, hFs⟩ := ih (sM j) _ _ (hT _ _ (Wm j) hTt (hγ j))
        refine ⟨F, hF, fun o => ?_⟩
        have := hFs o
        rwa [he _ _ (hγ j), he _ _ hDt, hC _ _ (hγ j), hC _ _ hDt] at this
      -- the successes at the first step: a second step, aimed
      have hsucc : ∀ j, ∃ F ∈ B (sS j), ∀ o, Small (A - L.q / 2 * (ρ ^ n * |C K - e K|))
          ((D (α j) * Q * D (β j) * (D t * K))ᴴ *
            (D (α j) * Q * D (β j) * (D t * E o * (D t)ᴴ) * (D (α j) * Q * D (β j))ᴴ - F o) *
              (D (α j) * Q * D (β j) * (D t * K))) := by
        intro j
        set M := D (α j) * Q * D (β j) with hMdef
        set E1 : Fin k → M2 := fun o => M * (D t * E o * (D t)ᴴ) * Mᴴ with hE1
        set K1 := M * (D t * K) with hK1
        have hT1 : T E1 K1 := hT _ _ M hTt (hMu j)
        set R1 := V * (M * D t)ᴴ with hR1
        have hMDt : (M * D t)ᴴ * (M * D t) = 1 := unitary_mul' (hMu j) hDt
        have hR1u : R1ᴴ * R1 = 1 := by
          rw [hR1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          calc M * D t * Vᴴ * (V * (M * D t)ᴴ) = M * D t * (Vᴴ * V) * (M * D t)ᴴ := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hV, Matrix.mul_one]; exact unitary_comm' hMDt
        have hR1u' : R1 * R1ᴴ = 1 := unitary_comm' hR1u
        have hR00 : Complex.normSq (R1 0 0) = 1 / 2 := hbal (α j) (β j) (hβ j)
        have hR01 : Complex.normSq (R1 0 1) = 1 / 2 := by have := row_zero_norm R1 hR1u'; linarith
        have hR1ne : R1 0 1 ≠ 0 := by
          intro h0; rw [h0, map_zero] at hR01; norm_num at hR01
        obtain ⟨Q', hQ', h00', h01', m2, wS', α', β', sS', m2', wM', Wm', sM', hwS', hwM', hqS', hsum', hα', hβ',
          hγ', hcomb'⟩ := L.quarter (sS j)
        have hcols := col_norms Q' hQ'
        have hQ10 : Complex.normSq (Q' 1 0) = 1 / 2 := by linarith [hcols.1]
        have hQ11 : Complex.normSq (Q' 1 1) = 1 / 2 := by linarith [hcols.2]
        have hQ1ne : Q' 1 1 ≠ 0 := by
          intro h0; rw [h0, map_zero] at hQ11; norm_num at hQ11
        obtain ⟨βs, hβs, hwaim⟩ := aim_sign wS' β' hβ' L.q hqS'
        obtain ⟨t', ht', hzero⟩ := bal_two R1 Q' (by rw [hR00, hR01]) hR1ne (by rw [hQ10, hQ11]) hQ1ne βs hβs
        have hDt' := D_unitary t' ht'
        apply near_turn_prior L (sS j) E1 K1 _ t' ht'
        have hT1t : T (fun o => D t' * E1 o * (D t')ᴴ) (D t' * K1) := hT E1 K1 (D t') hT1 hDt'
        have hMu' : ∀ i, (D (α' i) * Q' * D (β' i))ᴴ * (D (α' i) * Q' * D (β' i)) = 1 := fun i =>
          unitary_DQD _ _ _ (D_unitary _ (hα' i)) hQ' (D_unitary _ (sign_unit _ (hβ' i)))
        have hinv : ∀ W : M2, Wᴴ * W = 1 → e (W * (D t' * K1)) = e K ∧ C (W * (D t' * K1)) = C K := by
          intro W hW
          refine ⟨?_, ?_⟩
          · rw [he _ _ hW, he _ _ hDt', hK1, he _ _ (hMu j), he _ _ hDt]
          · rw [hC _ _ hW, hC _ _ hDt', hK1, hC _ _ (hMu j), hC _ _ hDt]
        have hmiss2 : ∀ i, ∃ F ∈ B (sM' i), ∀ o, Small A ((Wm' i * (D t' * K1))ᴴ *
            (Wm' i * (D t' * E1 o * (D t')ᴴ) * (Wm' i)ᴴ - F o) * (Wm' i * (D t' * K1))) := by
          intro i
          obtain ⟨F, hF, hFs⟩ := ih (sM' i) _ _ (hT _ _ (Wm' i) hT1t (hγ' i))
          refine ⟨F, hF, fun o => ?_⟩
          have := hFs o
          rwa [(hinv _ (hγ' i)).1, (hinv _ (hγ' i)).2] at this
        have hsucc2 : ∀ i, ∃ F ∈ B (sS' i), ∀ o, Small (if β' i = βs then e K else A)
            ((D (α' i) * Q' * D (β' i) * (D t' * K1))ᴴ *
              (D (α' i) * Q' * D (β' i) * (D t' * E1 o * (D t')ᴴ) * (D (α' i) * Q' * D (β' i))ᴴ - F o) *
                (D (α' i) * Q' * D (β' i) * (D t' * K1))) := by
          intro i
          set M' := D (α' i) * Q' * D (β' i) with hM'def
          have hT2 : T (fun o => M' * (D t' * E1 o * (D t')ᴴ) * M'ᴴ) (M' * (D t' * K1)) :=
            hT _ _ M' hT1t (hMu' i)
          by_cases hb : β' i = βs
          · -- the round finishes: the remainder is diagonal
            set U2 := R1 * (M' * D t')ᴴ with hU2
            have hU2z : U2 0 1 = 0 := by rw [hU2, hM'def, hb]; exact hzero (α' i)
            have hU2u : U2ᴴ * U2 = 1 := by
              have hM'Dt : (M' * D t')ᴴ * (M' * D t') = 1 := unitary_mul' (hMu' i) hDt'
              rw [hU2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              calc M' * D t' * R1ᴴ * (R1 * (M' * D t')ᴴ) = M' * D t' * (R1ᴴ * R1) * (M' * D t')ᴴ := by
                    simp only [Matrix.mul_assoc]
                _ = 1 := by rw [hR1u, Matrix.mul_one]; exact unitary_comm' hM'Dt
            have hW1 : (U2ᴴ)ᴴ * U2ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact unitary_comm' hU2u
            have hW2 : (U2ᴴ) 0 1 = 0 := by
              rw [Matrix.conjTranspose_apply, diag_of_unitary hU2u hU2z, star_zero]
            have hRd2 := hRd _ _ (U2ᴴ) hRV hW1 hW2
            have hR1h : R1ᴴ = M * D t * Vᴴ := by
              rw [hR1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            have hU2h : U2ᴴ = M' * D t' * R1ᴴ := by
              rw [hU2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            have hWV : U2ᴴ * V = M' * D t' * (M * D t) := by
              rw [hU2h, hR1h]
              calc M' * D t' * (M * D t * Vᴴ) * V = M' * D t' * (M * D t) * (Vᴴ * V) := by
                    simp only [Matrix.mul_assoc]
                _ = M' * D t' * (M * D t) := by rw [hV, Matrix.mul_one]
            have hpairE : (fun o => U2ᴴ * (V * E o * Vᴴ) * (U2ᴴ)ᴴ) =
                (fun o => M' * (D t' * E1 o * (D t')ᴴ) * M'ᴴ) := by
              funext o
              have h1 : U2ᴴ * (V * E o * Vᴴ) * (U2ᴴ)ᴴ = (U2ᴴ * V) * E o * (U2ᴴ * V)ᴴ :=
                conj_conj_mul (U2ᴴ) V (E o)
              rw [h1, hWV, hE1]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            have hpairK : U2ᴴ * (V * K) = M' * (D t' * K1) := by
              rw [← Matrix.mul_assoc, hWV, hK1]; simp only [Matrix.mul_assoc]
            rw [hpairE, hpairK] at hRd2
            obtain ⟨F, hF, hFs⟩ := hfin (sS' i) _ _ hT2 hRd2
            refine ⟨F, hF, fun o => ?_⟩
            have := hFs o
            rw [(hinv _ (hMu' i)).1] at this
            rw [if_pos hb]; exact this
          · obtain ⟨F, hF, hFs⟩ := ih (sS' i) _ _ hT2
            refine ⟨F, hF, fun o => ?_⟩
            have := hFs o
            rw [(hinv _ (hMu' i)).1, (hinv _ (hMu' i)).2] at this
            rw [if_neg hb]; exact this
        obtain ⟨F, hF, hFs⟩ := near_quarter_step (sS j) Q' wS' α' β' sS' wM' Wm' sM' hwS' hwM' hsum' hMu' hγ'
          hcomb' (fun o => D t' * E1 o * (D t')ᴴ) (D t' * K1) (fun i => if β' i = βs then e K else A)
          (fun _ => A) hsucc2 hmiss2
        refine ⟨F, hF, fun o => small_mono (hFs o) ?_⟩
        have hsplit : ∀ i, wS' i * (if β' i = βs then e K else A) =
            wS' i * A - (if β' i = βs then wS' i else 0) * (ρ ^ n * |C K - e K|) := by
          intro i; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          ← Finset.sum_mul]
        have hAs : (∑ i, wS' i) * A + (∑ i, wM' i) * A = A := by rw [← add_mul, hsum', one_mul]
        nlinarith [mul_nonneg hρn hX]
      obtain ⟨F, hF, hFs⟩ := near_quarter_step s Q wS α β sS wM Wm sM hwS hwM hsum hMu hγ hcomb
        (fun o => D t * E o * (D t)ᴴ) (D t * K) (fun _ => A - L.q / 2 * (ρ ^ n * |C K - e K|)) (fun _ => A)
        hsucc hmiss
      apply near_turn_prior L s E K _ t ht
      refine ⟨F, hF, fun o => small_mono (hFs o) ?_⟩
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hAs : (∑ i, wS i) * A + (∑ i, wM i) * A = A := by rw [← add_mul, hsum, one_mul]
      have hpow : ρ ^ (n + 1) = ρ ^ n * (1 - L.q * L.q / 2) := by rw [pow_succ]
      rw [hpow]
      nlinarith [mul_nonneg (sub_nonneg.mpr hqS) (mul_nonneg (show 0 ≤ L.q / 2 by linarith) (mul_nonneg hρn hX)),
        hA, hAs]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (|C K - e K| + 1) by positivity) hρ1
  obtain ⟨F, hF, hFs⟩ := claim n s E K hTE
  refine ⟨F, hF, fun o => small_mono (hFs o) ?_⟩
  have hX : 0 ≤ |C K - e K| := abs_nonneg _
  have h1 : ρ ^ n * (|C K - e K| + 1) < ε := by
    rwa [lt_div_iff₀ (by positivity)] at hn
  nlinarith [pow_nonneg hρ0 n]

end Retry

end APFSib.Tuple

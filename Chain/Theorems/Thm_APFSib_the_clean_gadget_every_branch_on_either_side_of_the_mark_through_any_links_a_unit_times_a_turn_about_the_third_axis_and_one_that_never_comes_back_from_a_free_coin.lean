/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_the_clean_gadget_every_branch_on_either_side_of_the_mark_through_any_links_a_unit_times_a_turn_about_the_third_axis_and_one_that_never_comes_back_from_a_free_coin
title: The clean gadget, every branch. The pair's mark at p, on either side, then the partner's tick along any axis
 through any links: at every pair of places each of the joint's four parts is nought but at (p, ahead) or (p, behind),
 so there are four branches, each leaving the carrier at p with its two parts multiplied by a diagonal matrix and the
 partner on the side its place fixes; each branch is a unit times a turn about the third axis, the four turns being
 i B/A, -i B/A, A/(i B) and A/(-i B) for the partner's parts A, B; the four squares sum to twice the partner's weight;
 and from a coin free in the builder's sense the turn i^j B/A never comes back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 11:38 Pacific: "Good proceed". This seat's NOTE of 10:34, section 3,
 the turn row ("Opposite side: by hand"), and section 5 item 2; the split agreed in the builder's MSG_229. The
 nonzero entries for both sides were already typed in this seat's the_turn_by_a_second_ways_number
 (APFSib.WorldsWords); what this file adds is every other entry (nought), the branches as matrices on the carrier's
 number, their shape, and the turn that never comes back. This seat's x-reading file of 11:26 (second_with,
 second_against, behind_eq_iff, ahead_eq_iff, made_off2, start_same, start_opp, ahead_ne_behind); the builder's coins of
 pass 293 (row 141) and their freeness in the Gaussian integers; toC_j (APFSib.WorldsWords).
status: Theorems about the joint after the pair's mark and the partner's tick, through any links, and about two by two
 complex matrices. Nothing is derived from the inputs.
statement: in words.
 1. (gd_tt, gd_tf, gd_ft, gd_ff, gd_off) After the pair's mark at p on any joint and a tick of the second way along k
    through l, at every pair of places (r, q): the two parts with the second way on its side with the axis are
    nought unless r = p and q is ahead of p, the two with it against nought unless r = p and q is behind p; there
    they are named phases times named combinations of the parts the mark kept; off those two pairs all four are
    nought.
 2. (post_same_ahead, post_same_behind, post_opp_ahead, post_opp_behind) With the carrier at p holding v and the
    partner there holding w, parts A and B: at each of the four branches the carrier's two parts, with the partner
    on the side its place fixes, are the branch's phase times diag(A, i B), diag(A, -i B), diag(i B, A) or
    diag(-i B, A) applied to v's parts, and with the partner on the other side they are nought.
 3. (diag_eq, diag_shape, ratio_unit, the_four_rows_sum) c times diag(a, b), a not nought, sandwiches every F as
    |c|^2 |a|^2 times D(b/a) sandwiching F; with the partner's parts of one length each turn b/a has length one; the
    four branches' squares sum to 2(|A|^2 + |B|^2) times one.
 4. (never_back_turn, gaussian_free) If no positive power of B is a power of i times the same power of A, then no
    positive power of i^j B/A is one; the builder's freeness of a coin in the Gaussian integers gives it in the
    complex numbers.
note: With 2 and 3, the clean gadget with a partner of parts of one length is an instrument of four branches, each
 c_j times a turn D(t_j), |c_j|^2 = 1/4 once divided by the square root of the total weight 4|A|^2; every branch
 ends with the carrier at p, its context unchanged, and the partner reset (call 68): the turn hypothesis hT of
 fragment_meets_the_step_laws and of the builder's realized_meets_the_step_laws, branch for branch, with weights 1/4.
 With a free coin of pass 293 as partner, t = i B/A never comes back (4). Not typed here: the instrument as a member
 of the fragment, which is the join. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_x_reading_every_branch_through_any_links_rank_one_with_its_post_vector_a_quarter_coin_at_every_class_from_every_context_and_each_branch_reads_along_one_axis
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.CleanGadget
open APFBridge APFSib.WorldsWords APFSib.XReading
open scoped Matrix

/-! ## 1. The joint after the clean gadget, at every pair of places -/

theorem gd_tt (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p u Φ) r q).1 =
      if r = p ∧ q = ahead k p then
        Complex.I ^ (l p).val * (cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 +
          Complex.I * cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1)
      else 0 := by
  rw [(second_with k l _ r q).1]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [NoCage.behind_ahead_self, made_at]
  · have h' : ¬ (r = p ∧ behind k q = p) := by rwa [behind_eq_iff]
    rw [made_off2 p u Φ _ _ h']
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    ring

theorem gd_tf (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p u Φ) r q).2 =
      if r = p ∧ q = ahead k p then
        Complex.I ^ (l p).val * (cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2 +
          Complex.I * cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2)
      else 0 := by
  rw [(second_with k l _ r q).2]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [NoCage.behind_ahead_self, made_at]
  · have h' : ¬ (r = p ∧ behind k q = p) := by rwa [behind_eq_iff]
    rw [made_off2 p u Φ _ _ h']
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    ring

theorem gd_ft (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p u Φ) r q).1 =
      if r = p ∧ q = behind k p then
        Complex.I ^ (-(l (behind k p))).val * (cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 -
          Complex.I * cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1)
      else 0 := by
  rw [(second_against k l _ r q).1]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [ahead_behind_self, made_at]
  · have h' : ¬ (r = p ∧ ahead k q = p) := by rwa [ahead_eq_iff]
    rw [made_off2 p u Φ _ _ h']
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    ring

theorem gd_ff (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p u Φ) r q).2 =
      if r = p ∧ q = behind k p then
        Complex.I ^ (-(l (behind k p))).val * (cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2 -
          Complex.I * cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2)
      else 0 := by
  rw [(second_against k l _ r q).2]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [ahead_behind_self, made_at]
  · have h' : ¬ (r = p ∧ ahead k q = p) := by rwa [ahead_eq_iff]
    rw [made_off2 p u Φ _ _ h']
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    ring


/-! ## 2. The four branches, with the carrier at p holding v and the partner there holding w -/

theorem post_same_ahead (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (ahead k p)).1, cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (ahead k p)).2] = Complex.I ^ (l p).val • (!![cpart true w, 0; 0, Complex.I * cpart false w] *ᵥ ![cpart true v, cpart false v]) ∧
    ![cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (ahead k p)).1, cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (ahead k p)).2] = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_same p v w
  refine ⟨?_, ?_⟩
  · rw [gd_tt, gd_tf, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ext i
    fin_cases i <;> simp
    all_goals ring
  · rw [gd_ft, gd_ff, if_neg (fun h => ahead_ne_behind k p h.2), if_neg (fun h => ahead_ne_behind k p h.2)]
    ext i
    fin_cases i <;> rfl

theorem post_same_behind (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (behind k p)).1, cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (behind k p)).2] = Complex.I ^ (-(l (behind k p))).val • (!![cpart true w, 0; 0, -(Complex.I * cpart false w)] *ᵥ ![cpart true v, cpart false v]) ∧
    ![cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (behind k p)).1, cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (behind k p)).2] = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_same p v w
  refine ⟨?_, ?_⟩
  · rw [gd_ft, gd_ff, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ext i
    fin_cases i <;> simp
    all_goals ring
  · rw [gd_tt, gd_tf, if_neg (fun h => (ahead_ne_behind k p).symm h.2), if_neg (fun h => (ahead_ne_behind k p).symm h.2)]
    ext i
    fin_cases i <;> rfl

theorem post_opp_ahead (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (ahead k p)).1, cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (ahead k p)).2] = Complex.I ^ (l p).val • (!![Complex.I * cpart false w, 0; 0, cpart true w] *ᵥ ![cpart true v, cpart false v]) ∧
    ![cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (ahead k p)).1, cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (ahead k p)).2] = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_opp p v w
  refine ⟨?_, ?_⟩
  · rw [gd_tt, gd_tf, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ext i
    fin_cases i <;> simp
    all_goals ring
  · rw [gd_ft, gd_ff, if_neg (fun h => ahead_ne_behind k p h.2), if_neg (fun h => ahead_ne_behind k p h.2)]
    ext i
    fin_cases i <;> rfl

theorem post_opp_behind (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (behind k p)).1, cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (behind k p)).2] = Complex.I ^ (-(l (behind k p))).val • (!![-(Complex.I * cpart false w), 0; 0, cpart true w] *ᵥ ![cpart true v, cpart false v]) ∧
    ![cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (behind k p)).1, cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))) p (behind k p)).2] = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_opp p v w
  refine ⟨?_, ?_⟩
  · rw [gd_ft, gd_ff, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ext i
    fin_cases i <;> simp
    all_goals ring
  · rw [gd_tt, gd_tf, if_neg (fun h => (ahead_ne_behind k p).symm h.2), if_neg (fun h => (ahead_ne_behind k p).symm h.2)]
    ext i
    fin_cases i <;> rfl


/-- Off the two pairs (p, ahead) and (p, behind), all four parts of the joint are nought. -/
theorem gd_off (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3)
    (h : ¬ (r = p ∧ q = ahead k p)) (h' : ¬ (r = p ∧ q = behind k p)) :
    cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p u Φ) r q).1 = 0 ∧
    cpart true (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p u Φ) r q).2 = 0 ∧
    cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p u Φ) r q).1 = 0 ∧
    cpart false (tickSecondThrough k l (APFPaper6.TwoWaysGrid.madePairF p u Φ) r q).2 = 0 := by
  rw [gd_tt, gd_tf, gd_ft, gd_ff, if_neg h, if_neg h, if_neg h', if_neg h']
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. Each branch is a unit times a turn about the third axis -/

open APFSib.Steering in
theorem diag_eq (a b : ℂ) (ha : a ≠ 0) : !![a, 0; 0, b] = a • D (b / a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]
  field_simp

open APFSib.Steering in
/-- c times the diagonal matrix (a, b), with a not nought, sandwiches every F as |c|²|a|² times the turn D(b/a)
sandwiching F. -/
theorem diag_shape (c a b : ℂ) (ha : a ≠ 0) (F : M2) :
    (c • !![a, 0; 0, b])ᴴ * F * (c • !![a, 0; 0, b]) =
      ((Complex.normSq c * Complex.normSq a : ℝ) : ℂ) • ((D (b / a))ᴴ * F * D (b / a)) := by
  rw [diag_eq a b ha, smul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  congr 1
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_mul]

/-- With the partner's parts of one length, every branch's turn has length one. -/
theorem ratio_unit (a b : ℂ) (ha : a ≠ 0) (h : Complex.normSq a = Complex.normSq b) : ‖b / a‖ = 1 := by
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr ha)]
  have h' : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, h]
  have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'
  exact this.symm

/-- The four branches' squares sum to twice the partner's weight: divided by its square root, the gadget's operators
sum to one. -/
theorem the_four_rows_sum (A B : ℂ) :
    (!![A, 0; 0, Complex.I * B])ᴴ * !![A, 0; 0, Complex.I * B] + (!![A, 0; 0, -(Complex.I * B)])ᴴ * !![A, 0; 0, -(Complex.I * B)] +
      (!![Complex.I * B, 0; 0, A])ᴴ * !![Complex.I * B, 0; 0, A] + (!![-(Complex.I * B), 0; 0, A])ᴴ * !![-(Complex.I * B), 0; 0, A] =
      ((2 * (Complex.normSq A + Complex.normSq B) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have eA : (starRingEnd ℂ) A * A = (Complex.normSq A : ℂ) := by rw [Complex.normSq_eq_conj_mul_self]
  have eB : (starRingEnd ℂ) B * B = (Complex.normSq B : ℂ) := by rw [Complex.normSq_eq_conj_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · linear_combination 2 * eA + 2 * eB - (2 * (starRingEnd ℂ) B * B) * (Complex.I_mul_I)
  · linear_combination 2 * eA + 2 * eB - (2 * (starRingEnd ℂ) B * B) * (Complex.I_mul_I)

/-! ## 4. A turn that never comes back -/

/-- If no positive power of B is a power of i times the same power of A, then no positive power of i^j B / A is
one. -/
theorem never_back_turn (A B : ℂ) (hA : A ≠ 0) (hfree : ∀ n : ℕ, 0 < n → ∀ m : ℕ, B ^ n ≠ Complex.I ^ m * A ^ n)
    (j : ℕ) : ∀ n : ℕ, 0 < n → (Complex.I ^ j * B / A) ^ n ≠ 1 := by
  intro n hn h
  apply hfree n hn (3 * j * n)
  have hAn : A ^ n ≠ 0 := pow_ne_zero n hA
  rw [div_pow, div_eq_one_iff_eq hAn, mul_pow] at h
  have h4 : Complex.I ^ (3 * j * n) * Complex.I ^ (j * n) = 1 := by
    rw [← pow_add, show 3 * j * n + j * n = 4 * (j * n) by ring, pow_mul, Complex.I_pow_four, one_pow]
  calc B ^ n = (Complex.I ^ (3 * j * n) * Complex.I ^ (j * n)) * B ^ n := by rw [h4, one_mul]
    _ = Complex.I ^ (3 * j * n) * ((Complex.I ^ j) ^ n * B ^ n) := by rw [← pow_mul]; ring
    _ = Complex.I ^ (3 * j * n) * A ^ n := by rw [h]

/-- The builder's freeness of a coin, read in the Gaussian integers, read in the complex numbers. -/
theorem gaussian_free (a b : GaussianInt) (h : ∀ n : ℕ, 0 < n → ∀ m : ℕ, b ^ n ≠ ⟨0, 1⟩ ^ m * a ^ n) :
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (GaussianInt.toComplex b) ^ n ≠ Complex.I ^ m * (GaussianInt.toComplex a) ^ n := by
  intro n hn m e
  apply h n hn m
  apply GaussianInt.toComplex_injective
  rw [map_pow, map_mul, map_pow, map_pow, toC_j, e]

end APFSib.CleanGadget

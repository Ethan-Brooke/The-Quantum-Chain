/-
name: APFSib_on_many_copies_of_a_state_nearly_the_whole_share_is_on_the_records_where_the_yeses_come_nearly_as_often_as_the_questions_own_share
title: On many copies of a state nearly the whole share is on the records where the yeses come nearly as often as the question's own share
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem whole on the rebuilt occupant, Closet eeb3f3892, 22 December 2026, on the author's word to him of 16:05, "Let's build closing theorem";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 how_often_in_shares: on N copies of a state, members of one context, let each be asked one question whose yes and no together return just what was there, and let its
 share be p. Then the share of the records with k yeses is the binomial one, and all but p (1 - p) / (N d^2) of the whole share is on records in which the yeses come
 p of the time, to closer than d.
note: Said of shares alone. That a share near the whole says what happens is not proved. N copies take n to the power N rings. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_CopiesOfAStateSideBySideAndTheRecordsCountedByTheirYeses
import Theorems.Thm_APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule
import Theorems.Thm_APFSib_states_and_events_of_two_members_of_one_context_have_the_tensor_products_of_their_matrices_and_the_frame_between_them_is_unitary
import Definitions.Def_APFSib_AQuestionOfEachOfTwoMembersAskedTogetherAndTheTwoMembersAsACompositeOfTheirFragments
import Definitions.Def_APFSib_WhatTwoMembersMakeTogetherTheirStatesAndEventsDoneTogetherAndTheFrameBetweenTheirPairsAndTheContextsRings

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {n : ℕ}

theorem bin_step (p : ℝ) (N k : ℕ) : bin p (N + 1) (k + 1) = p * bin p N k + (1 - p) * bin p N (k + 1) := by
  unfold bin
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
  rcases Nat.lt_or_ge k N with h | h
  · rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ (1 - p), pow_succ p]; ring
  · rw [Nat.choose_eq_zero_of_lt (show N < k + 1 by omega)]; push_cast; rw [pow_succ p]; ring

theorem bin_sum_step (p : ℝ) (N : ℕ) (g : ℕ → ℝ) : ∑ k ∈ Finset.range (N + 2), g k * bin p (N + 1) k =
    p * (∑ k ∈ Finset.range (N + 1), g (k + 1) * bin p N k) + (1 - p) * ∑ k ∈ Finset.range (N + 1), g k * bin p N k := by
  have top : bin p N (N + 1) = 0 := by simp [bin]
  have bot : bin p (N + 1) 0 = (1 - p) * bin p N 0 := by simp [bin, pow_succ']
  have e : ∑ k ∈ Finset.range (N + 1), g k * bin p N k = (∑ k ∈ Finset.range (N + 1), g (k + 1) * bin p N (k + 1)) + g 0 * bin p N 0 := by
    rw [← Finset.sum_range_succ' (fun k => g k * bin p N k), Finset.sum_range_succ (fun k => g k * bin p N k) (N + 1), top, mul_zero, add_zero]
  rw [Finset.sum_range_succ', bot, e, Finset.sum_congr rfl fun k _ => by rw [bin_step]]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

theorem bin_total (p : ℝ) (N : ℕ) : ∑ k ∈ Finset.range (N + 1), bin p N k = 1 := by
  induction N with
  | zero => simp [bin]
  | succ N ih =>
      have := bin_sum_step p N fun _ => 1
      simp only [one_mul, ih] at this
      rw [this]; ring

theorem bin_spread (p : ℝ) (N : ℕ) (c : ℝ) : ∑ k ∈ Finset.range (N + 1), (c - k) ^ 2 * bin p N k = N * p * (1 - p) + (c - N * p) ^ 2 := by
  induction N generalizing c with
  | zero => simp [bin]
  | succ N ih =>
      rw [bin_sum_step p N fun k => (c - k) ^ 2, ih c]
      have : ∑ k ∈ Finset.range (N + 1), (c - ((k + 1 : ℕ) : ℝ)) ^ 2 * bin p N k = N * p * (1 - p) + (c - 1 - N * p) ^ 2 := by
        rw [← ih (c - 1)]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [this]; push_cast; ring

theorem read_both {m : ℕ} (F : Kept m) (G : Kept n) (N L N' L' : ℕ) (E : Event m) (E' : Event n) :
    (rho (pairsKept F.1 G.1) * backOf (N * N') (L * L') (eventOfBoth E E')).trace = (rho F.1 * backOf N L E).trace * (rho G.1 * backOf N' L' E').trace := by
  rw [(a_state_of_each_is_a_state_of_both F G).2, backOf_both, both_mul, both_trace]

/-- The matrices' own reading of a count is binomial. -/
theorem read_count (F : Kept n) (N₀ L₀ : ℕ) (Y Z : Event n) (N k : ℕ) :
    (rho (copies F N).1 * backOf (N₀ ^ N) (L₀ ^ N) (count Y Z N k)).trace =
      (N.choose k : ℂ) * (rho F.1 * backOf N₀ L₀ Y).trace ^ k * (rho F.1 * backOf N₀ L₀ Z).trace ^ (N - k) := by
  set p := (rho F.1 * backOf N₀ L₀ Y).trace
  set r := (rho F.1 * backOf N₀ L₀ Z).trace
  induction N generalizing k with
  | zero =>
      cases k with
      | zero =>
          have : backOf (N₀ ^ 0) (L₀ ^ 0) (count Y Z 0 0) = 1 := by simp [backOf, count, runNum, ract]
          rw [this, mul_one, rho_trace (copies F 0)]; simp
      | succ k => simp [count, backOf]
  | succ N ih =>
      cases k with
      | zero =>
          show (rho (pairsKept F.1 (copies F N).1) * backOf (N₀ ^ (N + 1)) (L₀ ^ (N + 1)) (eventOfBoth Z (count Y Z N 0))).trace = _
          rw [pow_succ' N₀, pow_succ' L₀, read_both, ih]
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]; rw [pow_succ' r]
      | succ k =>
          show (rho (pairsKept F.1 (copies F N).1) * backOf (N₀ ^ (N + 1)) (L₀ ^ (N + 1))
            (eventOfBoth Y (count Y Z N k) ++ eventOfBoth Z (count Y Z N (k + 1)))).trace = _
          rw [backOf_append, mul_add, trace_add, pow_succ' N₀, pow_succ' L₀, read_both, read_both, ih, ih, Nat.choose_succ_succ, Nat.cast_add,
            Nat.succ_sub_succ]
          rcases Nat.lt_or_ge k N with h | h
          · rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ r, pow_succ p]; ring
          · rw [Nat.choose_eq_zero_of_lt (show N < k + 1 by omega)]; push_cast; rw [pow_succ p]; ring

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- What is read of a state is a real number, its share. -/
theorem reading_is_the_share (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (F : Kept n) :
    (rho F.1 * backOf N L E).trace = ((share eps (T n) N L E F.1 : ℝ) : ℂ) := by
  have im : (rho F.1 * backOf N L E).trace.im = 0 := by
    have : star (rho F.1 * backOf N L E).trace = (rho F.1 * backOf N L E).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, (rho_pos F.1).1, (backOf_pos N L E).1, trace_mul_comm]
    have := congrArg Complex.im this
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  exact Complex.ext (by rw [Complex.ofReal_re]; exact (the_share_is_a_trace eps heps (T n) (hT n) N L hN hL E F).1.symm) (by rw [im]; simp)

include heps hT in
/-- **20. How often, in shares.** Let `Y` and `Z` be a question's yes and no, that together return exactly what was there. On `N`
copies of a state, the share of the records in which `k` answered yes is binomial, in the question's own share `p`. And the
share of those in which the yeses come nearly as often as `p`, to closer than `δ`, is the whole but for `p (1 - p) / (N δ²)`. -/
theorem how_often_in_shares (F : Kept n) (N₀ L₀ : ℕ) (h1 : 1 ≤ N₀) (h2 : 1 ≤ L₀) (Y Z : Event n)
    (all : ∀ G : Kept n, share eps (T n) N₀ L₀ Y G.1 + share eps (T n) N₀ L₀ Z G.1 = 1) (N : ℕ) :
    let p := share eps (T n) N₀ L₀ Y F.1
    (∀ k, share eps (T (rings n N)) (N₀ ^ N) (L₀ ^ N) (count Y Z N k) (copies F N).1 = bin p N k) ∧
      ∀ δ : ℝ, 0 < δ → 1 ≤ N → 1 - p * (1 - p) / (N * δ ^ 2) ≤
        share eps (T (rings n N)) (N₀ ^ N) (L₀ ^ N) (nearly Y Z p δ N) (copies F N).1 := by
  intro p
  have a : 1 ≤ N₀ ^ N := Nat.one_le_pow _ _ h1
  have b : 1 ≤ L₀ ^ N := Nat.one_le_pow _ _ h2
  have pr : share eps (T n) N₀ L₀ Z F.1 = 1 - p := by have := all F; simp only [p]; linarith
  have each : ∀ k, share eps (T (rings n N)) (N₀ ^ N) (L₀ ^ N) (count Y Z N k) (copies F N).1 = bin p N k := fun k => by
    have h := read_count F N₀ L₀ Y Z N k
    rw [reading_is_the_share eps heps T hT _ _ a b, reading_is_the_share eps heps T hT _ _ h1 h2, reading_is_the_share eps heps T hT _ _ h1 h2, pr] at h
    rw [bin]; exact_mod_cast h
  refine ⟨each, fun δ hδ hN => ?_⟩
  classical
  have p0 : 0 ≤ p := share_nonneg eps heps (T n) (hT n) N₀ L₀ h1 h2 Y F
  have p1 : p ≤ 1 := by have := share_nonneg eps heps (T n) (hT n) N₀ L₀ h1 h2 Z F; rw [pr] at this; linarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  let B : ℕ → ℝ := bin p N
  have B0 : ∀ k, 0 ≤ B k := fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p0 _)) (pow_nonneg (by linarith) _)
  have s1 : ∑ k ∈ Finset.range (N + 1), B k = 1 := bin_total p N
  have s2 : ∑ k ∈ Finset.range (N + 1), (N * p - k) ^ 2 * B k = N * p * (1 - p) := by rw [bin_spread p N (N * p)]; ring
  -- the share of the near records, as a sum
  have near : share eps (T (rings n N)) (N₀ ^ N) (L₀ ^ N) (nearly Y Z p δ N) (copies F N).1 =
      ∑ k ∈ (Finset.range (N + 1)).filter fun k : ℕ => |(k : ℝ) / N - p| < δ, B k := by
    have add : ∀ l : List ℕ, share eps (T (rings n N)) (N₀ ^ N) (L₀ ^ N) (l.flatMap (count Y Z N)) (copies F N).1 = (l.map B).sum := fun l => by
      induction l with
      | nil => simp [share]
      | cons k l ih =>
          rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, show B k = _ from (each k).symm]
          rw [share, share, share, List.map_append, List.sum_append, add_div]
    rw [nearly, add]
    rw [Finset.sum, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.map_coe, Multiset.sum_coe]
  rw [near]
  have split := Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun k : ℕ => |(k : ℝ) / N - p| < δ) B
  have far : ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => ¬|(k : ℝ) / N - p| < δ), B k ≤ p * (1 - p) / (N * δ ^ 2) := by
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    have term : ∀ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => ¬|(k : ℝ) / N - p| < δ), B k * (N * δ ^ 2) ≤ (N * p - k) ^ 2 * B k / N := fun k hk => by
      have h := not_lt.1 (Finset.mem_filter.1 hk).2
      have e : (N * p - k) ^ 2 = N ^ 2 * |(k : ℝ) / N - p| ^ 2 := by rw [sq_abs]; field_simp; ring
      have : δ ^ 2 ≤ |(k : ℝ) / N - p| ^ 2 := by gcongr
      rw [e, le_div_iff₀ N0]
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (B0 k) (sq_nonneg (N : ℝ)))
      nlinarith
    refine (Finset.sum_le_sum term).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
      div_nonneg (mul_nonneg (sq_nonneg _) (B0 k)) N0.le).trans ?_)
    rw [← Finset.sum_div, s2]
    apply le_of_eq; field_simp
  linarith

end APFSib.ClosingOnTheOccupant

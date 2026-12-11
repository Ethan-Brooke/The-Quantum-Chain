/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_the_round_repeated_until_a_path_has_both_meetings_does_CZ_up_to_turns_on_paths_keeping_all_but_the_runs_that_never_reach_it_and_the_rounds_that_tell
title: For the one world, the round repeated until a path has both meetings does CZ up to turns, on paths keeping
 all but the runs that never reach it and the rounds that tell
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:58 Pacific: "proceed", to this seat's line on the builder's rows 232 and 233 and
 the round repeated. Row 235 (the round for the one world); this pass's rows on a program repeated.
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, with the
 one world's rule of meeting.
statement: in words. u and v are two numbers other than helper 3.
 1. (shuffle, turns_then_CZ) A multiple of turns of u and v, CZ on u and v and a map on helper 3, after a multiple of a
    turn of u and a map on helper 3, is again a multiple of turns of u and v, CZ and a map on helper 3.
 2. (for_the_one_world_the_round_repeated_until_a_path_has_both_meetings_does_CZ_up_to_turns) There are rounds
    R n, and for any two situations whose places share a parity a number p above nought and at most one, so
    that from every s with u and v at those situations, the round R n repeated at most N times, until a path has
    both meetings, has paths where
    (a) every path leaves every number but helper 3 where it was;
    (b) a path that stopped with no round whose reading tells is a multiple of turns of u and v, CZ on u and v,
        and a map on helper 3;
    (c) those paths keep at least 1 - (1 - p)^N - N (1/3)^n of every vector;
    (d) the paths together keep the whole of every vector.
note: What this does not say. The turns of (b) are not typed as told to the end: a round's tag does not carry the
 column the helper held at its first meeting, and the turn of u depends on that column. So nothing here undoes
 the turns, and nothing here says the repeated round is near CZ. p is set by the two situations. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_a_round_does_CZ_up_to_turns_with_a_share_set_by_the_two_numbers_situations_or_leaves_a_turn_of_the_first_or_nothing_or_tells_with_at_most_a_third_to_the_depth
import Theorems.Thm_APFSib_a_program_repeated_until_its_tag_stops_has_the_paths_its_rounds_build_and_where_each_round_stops_with_share_p_the_stopped_paths_keep_all_but_one_less_p_to_the_number_of_rounds

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Reach APFOne.Parity APFSib.ResRetry APFPaper6.TurnRule3 APFSib.BridgeThm APFSib.FlatHelper
  APFSib.FlatHelperThm APFSib.Telling APFSib.Round APFSib.RoundThm APFSib.Repeat APFSib.RepeatThm

namespace APFSib.OneWorldRepeatThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

/-- Six maps set in a new order, where two pairs of them commute. -/
theorem shuffle (A1 A2 Cz E B E' : Matrix W4 W4 ℂ) (hc : E * B = B * E)
    (hd : A2 * Cz * B = B * (A2 * Cz)) :
    (A1 * A2 * Cz * E) * (B * E') = A1 * B * A2 * Cz * (E * E') := by
  calc (A1 * A2 * Cz * E) * (B * E') = A1 * (A2 * Cz) * (E * B) * E' := by simp only [Matrix.mul_assoc]
    _ = A1 * (A2 * Cz) * (B * E) * E' := by rw [hc]
    _ = A1 * (A2 * Cz * B) * E * E' := by simp only [Matrix.mul_assoc]
    _ = A1 * (B * (A2 * Cz)) * E * E' := by rw [hd]
    _ = A1 * B * A2 * Cz * (E * E') := by simp only [Matrix.mul_assoc]

/-- **Turns, then CZ up to turns.** -/
theorem turns_then_CZ (u v : Fin 4) (hu : u ≠ 3) (a b : Matrix W4 W4 ℂ)
    (ha : ∃ (c : ℂ) (g1 g2 : Fin 2 → ℂ) (X : M2'), (∀ x, ‖g1 x‖ = 1) ∧ (∀ x, ‖g2 x‖ = 1) ∧
      a = c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v * onWay4 3 X))
    (hb : ∃ (c : ℂ) (g : Fin 2 → ℂ) (X : M2'), (∀ x, ‖g x‖ = 1) ∧
      b = c • (onWay4 u (Matrix.diagonal g) * onWay4 3 X)) :
    ∃ (c : ℂ) (g1 g2 : Fin 2 → ℂ) (X : M2'), (∀ x, ‖g1 x‖ = 1) ∧ (∀ x, ‖g2 x‖ = 1) ∧
      a * b = c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v * onWay4 3 X) := by
  obtain ⟨c, g1, g2, X, hg1, hg2, rfl⟩ := ha
  obtain ⟨c', g', X', hg', rfl⟩ := hb
  refine ⟨c * c', fun x => g1 x * g' x, g2, X * X', fun x => ?_, hg2, ?_⟩
  · rw [norm_mul, hg1, hg', one_mul]
  · have hd : onWay4 v (Matrix.diagonal g2) * czOn u v * onWay4 u (Matrix.diagonal g') =
        onWay4 u (Matrix.diagonal g') * (onWay4 v (Matrix.diagonal g2) * czOn u v) := by
      simp only [APFSib.OneHelperThm.onWay4_diagonal, czOn, Matrix.diagonal_mul_diagonal]
      congr 1
      funext w
      ring
    have e1 : onWay4 u (Matrix.diagonal fun x => g1 x * g' x) =
        onWay4 u (Matrix.diagonal g1) * onWay4 u (Matrix.diagonal g') := by
      rw [APFSib.LabelTreeThm.onWay4_mul, Matrix.diagonal_mul_diagonal]
    have e2 : onWay4 3 (X * X') = onWay4 3 X * onWay4 3 X' := (APFSib.LabelTreeThm.onWay4_mul 3 X X').symm
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, e1, e2,
      shuffle _ _ _ _ _ _ (APFSib.OneHelperThm.onWay4_comm 3 u (Ne.symm hu) X (Matrix.diagonal g')) hd]

/-- **For the one world, the round repeated until a path has both meetings does CZ up to turns.** -/
theorem for_the_one_world_the_round_repeated_until_a_path_has_both_meetings_does_CZ_up_to_turns
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) :
    ∃ R : ℕ → HProg sem oneWorldMeets TryTag, ∀ x0 y0 : Sit, par y0.2.2 = par x0.2.2 →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ (n N : ℕ) (s : Fin 4 → Sit), s u = x0 → s v = y0 →
        ∃ m : Multiset (List TryTag × (Fin 4 → Sit) × Matrix W4 W4 ℂ), HasPaths (repP isGate (R n) N) s m ∧
          (∀ x ∈ m, ∀ i, i ≠ 3 → x.2.1 i = s i) ∧
          (∀ x ∈ m, x.1.any isGate = true → x.1.any isTelling = false →
            ∃ (c : ℂ) (g1 g2 : Fin 2 → ℂ) (X : M2'), (∀ a, ‖g1 a‖ = 1) ∧ (∀ a, ‖g2 a‖ = 1) ∧
              x.2.2 = c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v *
                onWay4 3 X)) ∧
          (∀ ψ : W4 → ℂ, (1 - (1 - p) ^ N - N * (1 / 3 : ℝ) ^ n) * wt ψ ≤
            mass (fun l : List TryTag => l.any isGate && !l.any isTelling) ψ m) ∧
          (∀ ψ : W4 → ℂ, mass (fun _ : List TryTag => true) ψ m = wt ψ) := by
  obtain ⟨R, hR⟩ := APFSib.OneWorldRoundThm.for_the_one_world_a_round_does_CZ_up_to_turns_with_a_share_set_by_the_two_numbers_situations
    sem h1 h2 u v hu hv
  refine ⟨R, fun x0 y0 hpar => ?_⟩
  obtain ⟨p, hp, hall⟩ := hR x0 y0 hpar
  refine ⟨min p 1, lt_min hp one_pos, min_le_right _ _, fun n N s hsu hsv => ?_⟩
  choose! mR hmR using hall n
  have hI : ∀ e : Fin 4 → Sit, (∀ i, i ≠ 3 → e i = s i) → e u = x0 ∧ e v = y0 :=
    fun e he => ⟨(he u hu).trans hsu, (he v hv).trans hsv⟩
  have hkeep : ∀ e : Fin 4 → Sit, (∀ i, i ≠ 3 → e i = s i) → ∀ x ∈ mR e, ∀ i, i ≠ 3 → x.2.1 i = s i :=
    fun e he x hx i hi => ((hmR e (hI e he).1 (hI e he).2).2.1 x hx i hi).trans (he i hi)
  have hs : ∀ i, i ≠ 3 → s i = s i := fun _ _ => rfl
  have htot : ∀ e : Fin 4 → Sit, (∀ i, i ≠ 3 → e i = s i) → ∀ ψ : W4 → ℂ,
      mass (fun _ : TryTag => true) ψ (mR e) = wt ψ :=
    fun e he => (hmR e (hI e he).1 (hI e he).2).2.2.2.2.2.2.2
  refine ⟨repM isGate mR N s, ?_, ?_, ?_, ?_, ?_⟩
  · exact rep_paths isGate (R n) mR (fun e => ∀ i, i ≠ 3 → e i = s i)
      (fun e he => (hmR e (hI e he).1 (hI e he).2).1) hkeep N s hs
  · exact rep_keeps isGate mR (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep N s hs
  · refine rep_maps isGate isTelling mR (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep
      (fun M => ∃ (c : ℂ) (g1 g2 : Fin 2 → ℂ) (X : M2'), (∀ a, ‖g1 a‖ = 1) ∧ (∀ a, ‖g2 a‖ = 1) ∧
        M = c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v * onWay4 3 X))
      (fun M => ∃ (c : ℂ) (g : Fin 2 → ℂ) (X : M2'), (∀ a, ‖g a‖ = 1) ∧
        M = c • (onWay4 u (Matrix.diagonal g) * onWay4 3 X))
      (fun e he x hx hg _ => (hmR e (hI e he).1 (hI e he).2).2.2.1 x hx hg)
      (fun e he x hx hg ht => ?_) (fun a b ha hb => turns_then_CZ u v hu a b ha hb) N s hs
    obtain ⟨-, -, -, hundo, hnone, -⟩ := hmR e (hI e he).1 (hI e he).2
    cases hx1 : x.1 with
    | none =>
      obtain ⟨X, hX⟩ := hnone x hx hx1
      refine ⟨1, fun _ => 1, X, fun _ => norm_one, ?_⟩
      rw [hX, one_smul, Matrix.diagonal_one, APFSib.OneTryThm.onWay4_one, Matrix.one_mul]
    | gate r1 r2 G R' =>
      rw [hx1] at hg
      exact absurd hg (by simp [isGate])
    | undo r1 G R' =>
      exact hundo x hx (by rw [hx1]; rfl) ht
  · intro ψ
    exact the_rounds_that_stop_with_no_bad_round_keep_all_but_a_little isGate isTelling mR
      (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep htot (min p 1) ((1 / 3 : ℝ) ^ n) (min_le_right _ _)
      (by positivity)
      (fun e he φ => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (wt_nonneg φ))
        ((hmR e (hI e he).1 (hI e he).2).2.2.2.2.2.1 φ))
      (fun e he φ => (hmR e (hI e he).1 (hI e he).2).2.2.2.2.2.2.1 φ) N s hs ψ
  · exact rep_total isGate mR (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep htot N s hs

end APFSib.OneWorldRepeatThm

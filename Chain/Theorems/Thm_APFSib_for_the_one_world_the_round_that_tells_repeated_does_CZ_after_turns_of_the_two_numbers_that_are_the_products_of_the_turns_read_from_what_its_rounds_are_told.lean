/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_the_round_that_tells_repeated_does_CZ_after_turns_of_the_two_numbers_that_are_the_products_of_the_turns_read_from_what_its_rounds_are_told
title: For the one world, the round that tells, repeated, does CZ after turns of the two numbers that are the
 products of the turns read from what its rounds are told
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:54 Pacific: "proceed", to this seat's line on the repeated round with the turns
 of all its rounds named. This pass's rows on the turns over a list of rounds. Row 243 (the round that tells for
 the one world); row 237 (a program repeated); row 238, whose proof this row's follows step for step, and its
 shuffle.
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, with the
 one world's rule of meeting.
statement: in words. u and v are two numbers other than helper 3.
 1. (turns_then_CZ_named) A multiple of the turn g1 of u, the turn g2 of v, CZ on u and v and a map on helper 3,
    after a multiple of a turn g' of u and a map on helper 3, is the product of the multiples times the turn
    g1 g' of u, the turn g2 of v, CZ and the product of the maps on helper 3.
 2. (for_the_one_world_the_round_that_tells_repeated_does_CZ_after_the_products_of_its_rounds_turns) There are
    rounds R n that tell, and for any two situations whose places share a parity a number p above nought and at
    most one, so that from every s with u and v at those situations, the round R n repeated at most N times,
    until a path has both meetings, has paths where
    (a) every path leaves every number but helper 3 where it was;
    (b) on a path that stopped with no round whose reading tells, listTurnU and listTurnV of the tags of its
        rounds are of size one, and the path is a multiple of those turns of u and v, CZ on u and v, and a map
        on helper 3;
    (c) those paths keep at least 1 - (1 - p)^N - N (1/3)^n of every vector;
    (d) the paths together keep the whole of every vector.
note: It is row 238 with the turns named: each end of the repeated round is told the tags of its rounds, and the
 turns are functions of those. What it does not say: the undoing of the turns, or nearness to CZ. The multiple
 may be nought. p is set by the two situations. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_a_round_that_tells_does_CZ_after_turns_of_the_two_numbers_read_from_what_its_end_is_told_or_a_turn_so_read_or_nothing_or_tells_with_the_rounds_shares
import Theorems.Thm_APFSib_for_the_one_world_the_round_repeated_until_a_path_has_both_meetings_does_CZ_up_to_turns_on_paths_keeping_all_but_the_runs_that_never_reach_it_and_the_rounds_that_tell
import Theorems.Thm_APFSib_a_repeated_programs_stopped_paths_have_a_form_that_may_name_their_tags_and_the_turns_over_a_list_of_rounds_multiply_round_by_round

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Reach APFOne.Parity APFSib.ResRetry APFPaper6.TurnRule3 APFSib.BridgeThm APFSib.FlatHelper
  APFSib.FlatHelperThm APFSib.Telling APFSib.Round APFSib.RoundThm APFSib.Repeat APFSib.RepeatThm
  APFSib.TellRound APFSib.TellRepeat APFSib.TellRepeatThm

namespace APFSib.OneWorldTellRepeatThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

/-- **Turns, then CZ after turns, with the turns named.** -/
theorem turns_then_CZ_named (u v : Fin 4) (hu : u ≠ 3) (c c' : ℂ) (g1 g2 g' : Fin 2 → ℂ) (X X' : M2') :
    (c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v * onWay4 3 X)) *
        (c' • (onWay4 u (Matrix.diagonal g') * onWay4 3 X')) =
      (c * c') • (onWay4 u (Matrix.diagonal fun x => g1 x * g' x) * onWay4 v (Matrix.diagonal g2) * czOn u v *
        onWay4 3 (X * X')) := by
  have hd : onWay4 v (Matrix.diagonal g2) * czOn u v * onWay4 u (Matrix.diagonal g') =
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
    APFSib.OneWorldRepeatThm.shuffle _ _ _ _ _ _
      (APFSib.OneHelperThm.onWay4_comm 3 u (Ne.symm hu) X (Matrix.diagonal g')) hd]

/-- **For the one world, the round that tells, repeated, does CZ after the products of its rounds' turns.** -/
theorem for_the_one_world_the_round_that_tells_repeated_does_CZ_after_the_products_of_its_rounds_turns
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) :
    ∃ R : ℕ → HProg sem oneWorldMeets (Option M2' × TryTag), ∀ x0 y0 : Sit, par y0.2.2 = par x0.2.2 →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ (n N : ℕ) (s : Fin 4 → Sit), s u = x0 → s v = y0 →
        ∃ m : Multiset (List (Option M2' × TryTag) × (Fin 4 → Sit) × Matrix W4 W4 ℂ),
          HasPaths (repP (fun t : Option M2' × TryTag => isGate t.2) (R n) N) s m ∧
          (∀ x ∈ m, ∀ i, i ≠ 3 → x.2.1 i = s i) ∧
          (∀ x ∈ m, x.1.any (fun t => isGate t.2) = true → x.1.any (fun t => isTelling t.2) = false →
            (∀ a, ‖listTurnU x.1 a‖ = 1) ∧ (∀ a, ‖listTurnV x.1 a‖ = 1) ∧
            ∃ (c : ℂ) (X : M2'), x.2.2 = c • (onWay4 u (Matrix.diagonal (listTurnU x.1)) *
              onWay4 v (Matrix.diagonal (listTurnV x.1)) * czOn u v * onWay4 3 X)) ∧
          (∀ ψ : W4 → ℂ, (1 - (1 - p) ^ N - N * (1 / 3 : ℝ) ^ n) * wt ψ ≤
            mass (fun l : List (Option M2' × TryTag) =>
              l.any (fun t => isGate t.2) && !l.any (fun t => isTelling t.2)) ψ m) ∧
          (∀ ψ : W4 → ℂ, mass (fun _ : List (Option M2' × TryTag) => true) ψ m = wt ψ) := by
  obtain ⟨R, hR⟩ := APFSib.OneWorldTellRoundThm.for_the_one_world_a_round_that_tells_does_CZ_after_the_turns_read_from_what_it_is_told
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
      mass (fun _ : Option M2' × TryTag => true) ψ (mR e) = wt ψ :=
    fun e he => (hmR e (hI e he).1 (hI e he).2).2.2.2.2.2.2.2
  refine ⟨repM (fun t : Option M2' × TryTag => isGate t.2) mR N s, ?_, ?_, ?_, ?_, ?_⟩
  · exact rep_paths (fun t : Option M2' × TryTag => isGate t.2) (R n) mR (fun e => ∀ i, i ≠ 3 → e i = s i)
      (fun e he => (hmR e (hI e he).1 (hI e he).2).1) hkeep N s hs
  · exact rep_keeps (fun t : Option M2' × TryTag => isGate t.2) mR (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep N s hs
  · refine rep_maps_tagged (fun t : Option M2' × TryTag => isGate t.2) (fun t => isTelling t.2) mR
      (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep
      (fun l M => (∀ a, ‖listTurnU l a‖ = 1) ∧ (∀ a, ‖listTurnV l a‖ = 1) ∧
        ∃ (c : ℂ) (X : M2'), M = c • (onWay4 u (Matrix.diagonal (listTurnU l)) *
          onWay4 v (Matrix.diagonal (listTurnV l)) * czOn u v * onWay4 3 X))
      (fun e he x hx hg _ => ?_) (fun e he x hx hg ht l M hP => ?_) N s hs
    · obtain ⟨hU, hV, c, X, hE⟩ := (hmR e (hI e he).1 (hI e he).2).2.2.1 x hx hg
      simp only [listTurnU_single, listTurnV_single]
      exact ⟨hU, hV, c, X, hE⟩
    · obtain ⟨hLU, hLV, c, X, rfl⟩ := hP
      have hg' : isGate x.1.2 = false := hg
      have ht' : isTelling x.1.2 = false := ht
      have hQ : (∀ a, ‖tagTurnU x.1 a‖ = 1) ∧
          ∃ (c' : ℂ) (X' : M2'), x.2.2 = c' • (onWay4 u (Matrix.diagonal (tagTurnU x.1)) * onWay4 3 X') := by
        obtain ⟨-, -, -, hundo, hnone, -⟩ := hmR e (hI e he).1 (hI e he).2
        cases hx1 : x.1.2 with
        | none =>
          obtain ⟨X', hX'⟩ := hnone x hx hx1
          have e1 : x.1 = (x.1.1, TryTag.none) := Prod.ext rfl hx1
          rw [e1, tagTurnU_none]
          exact ⟨fun _ => norm_one, 1, X', by
            rw [hX', one_smul, Matrix.diagonal_one, APFSib.OneTryThm.onWay4_one, Matrix.one_mul]⟩
        | gate r1 r2 G R' =>
          rw [hx1] at hg'
          exact absurd hg' (by simp [isGate])
        | undo r1 G R' =>
          exact hundo x hx (by rw [hx1]; rfl) ht'
      obtain ⟨hU, c', X', hx2⟩ := hQ
      have hV1 : tagTurnV x.1 = fun _ => 1 := tagTurnV_not_gate x.1 hg'
      have eU : listTurnU (x.1 :: l) = fun a => listTurnU l a * tagTurnU x.1 a :=
        funext fun a => by rw [listTurnU_cons, mul_comm]
      have eV : listTurnV (x.1 :: l) = listTurnV l := funext fun a => by rw [listTurnV_cons, hV1, one_mul]
      refine ⟨fun a => by rw [listTurnU_cons, norm_mul, hU, hLU, one_mul],
        fun a => by rw [eV]; exact hLV a, c * c', X * X', ?_⟩
      rw [hx2, turns_then_CZ_named u v hu, eU, eV]
  · intro ψ
    exact the_rounds_that_stop_with_no_bad_round_keep_all_but_a_little
      (fun t : Option M2' × TryTag => isGate t.2) (fun t => isTelling t.2) mR
      (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep htot (min p 1) ((1 / 3 : ℝ) ^ n) (min_le_right _ _)
      (by positivity)
      (fun e he φ => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (wt_nonneg φ))
        ((hmR e (hI e he).1 (hI e he).2).2.2.2.2.2.1 φ))
      (fun e he φ => (hmR e (hI e he).1 (hI e he).2).2.2.2.2.2.2.1 φ) N s hs ψ
  · exact rep_total (fun t : Option M2' × TryTag => isGate t.2) mR (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep htot
      N s hs

end APFSib.OneWorldTellRepeatThm

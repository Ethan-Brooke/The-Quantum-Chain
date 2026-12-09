/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_a_round_does_CZ_up_to_turns_with_a_share_set_by_the_two_numbers_situations_or_leaves_a_turn_of_the_first_or_nothing_or_tells_with_at_most_a_third_to_the_depth
title: For the one world, a round does CZ up to turns with a share set by the two numbers' situations; or it leaves
 a turn of the first, or nothing, or tells with weight at most a third to the depth
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:30 Pacific: "Proceed", to this seat's line "Next I join the helper brought and the
 try into one round, with its paths' kinds and shares."; 08:44: "Return to the previous work and continue". This
 pass's round. Rows 223, 224, 227, 228 and 231 of this seat. The builder's walk home with one weight for every
 target (pass 323, row 229) and his the_x_reading_leaves_a_corner_read_on_a_unit_axis (pass 314).
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, under the
 one world's rule of meeting.
statement: in words. Number 3 is the helper; u and v are numbers other than 3.
 1. (a_try_whose_run_is_set_by_the_helper_and_the_second_number) Row 224's try, with its run chosen from the
    situations of the helper and of v alone: where u meets the helper and v's place has the helper's parity, the
    weight on the paths with both meetings is G times the vector's, G above nought and set by those two
    situations; and every such path, after a helper that came in flat, is CZ up to turns.
 2. (a_good_path_of_the_helper_brought_meets_the_number_holding_a_flat_column) Row 228's reading of the good paths,
    from the walk's paths as given.
 3. (for_the_one_world_a_round_does_CZ_up_to_turns_with_a_share_set_by_the_two_numbers_situations) There is a
    round for each depth n of undo such that, for all situations x0 of u and y0 of v whose places share a parity,
    there is p above nought, and wherever u is at x0 and v at y0 the round has paths m with:
    (a) every path leaves every number but the helper where it was;
    (b) every path with both meetings is a multiple of a turn of u, a turn of v, CZ on u and v, and a map on the
        helper alone;
    (c) every path with one meeting whose tag is not telling is a multiple of a turn of u and a map on the helper
        alone;
    (d) every path told that nothing was done is a map on the helper alone;
    (e) the paths with both meetings keep at least p of every vector;
    (f) the telling paths keep at most one third to the n of every vector;
    (g) all the paths together keep the whole of every vector.
note: p is one number for every start of the helper and of the fourth number, and for every depth. It depends on
 the situations of u and v: through row 228's share, and through the run from u's place to v's, which is longer
 the farther they are. In (b) and (c) the multiple may be nought; then the path weighs nothing. Nothing here says
 which turns a path leaves; they are read from its tag. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_every_programs_paths_keep_the_whole_of_every_vector_and_the_round_has_the_bringings_paths_each_followed_by_the_trys_with_the_shares_of_its_kinds_from_theirs
import Theorems.Thm_APFSib_for_the_one_world_the_helper_is_brought_to_a_number_holding_a_column_with_entries_of_one_size_and_its_good_paths_keep_a_share_above_nought_set_by_that_numbers_situation
import Theorems.Thm_APFSib_for_the_one_world_the_trys_paths_whose_reading_tells_weigh_at_most_a_third_to_the_depth_of_undo_and_the_other_paths_with_one_meeting_are_multiples_of_a_turn
import Theorems.Thm_APFOne_the_walk_home_on_its_helper_with_one_weight_for_every_target_a_third_to_the_fifty_seventh_over_four_named_before_the_context_and_place

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Reach APFOne.Parity APFSib.ResRetry APFPaper6.TurnRule3 APFSib.BridgeThm APFSib.FlatHelper
  APFSib.FlatHelperThm APFSib.OneWorldTryThm APFSib.OneWorldBringThm APFSib.Telling APFSib.UndoWeightThm
  APFSib.OneWorldUndoThm APFSib.Round APFSib.RoundThm

namespace APFSib.OneWorldRoundThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Row 224's try, with its run chosen from the situations of the helper and of `v` alone. -/
theorem a_try_whose_run_is_set_by_the_helper_and_the_second_number (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) :
    ∃ (jsOf : Sit → Sit → List ℕ) (G : Sit → Sit → ℝ),
      (∀ x y : Sit, par y.2.2 = par x.2.2 → 0 < G x y) ∧
      ∀ s : Fin 4 → Sit, oneWorldMeets (s u) (s 3) = true → par (s v).2.2 = par (s 3).2.2 →
        (∀ (n : ℕ) (ψ : W4 → ℂ), mass isGate ψ
          (APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
            (fun s' => jsOf (s' 3) (s' v)) n s) = G (s 3) (s v) * wt ψ) ∧
        ∀ (n : ℕ), ∀ x ∈ APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4))
            (fun _ => (1 : Fin 4)) (fun s' => jsOf (s' 3) (s' v)) n s, isGate x.1 = true →
          ∀ f e : Fin 2 → ℂ, ‖f 1‖ = ‖f 0‖ → f 0 ≠ 0 →
            ∃ (c : ℂ) (g1 g2 y : Fin 2 → ℂ), (∀ a, ‖g1 a‖ = 1) ∧ (∀ a, ‖g2 a‖ = 1) ∧
              x.2.2 * onWay4 3 (Matrix.vecMulVec f e) =
                c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v *
                  onWay4 3 (Matrix.vecMulVec y e)) := by
  have H : ∀ x y : Sit, ∃ js : List ℕ, par y.2.2 = par x.2.2 →
      (RunOK sem (fun _ => (2 : Fin 4)) x js ∧
        (runEnd sem (fun _ => (2 : Fin 4)) x js).2 = (y.2.1, y.2.2) ∧
        (∀ i j, ‖runMap sem (fun _ => (2 : Fin 4)) x js i j‖ =
          ‖runMap sem (fun _ => (2 : Fin 4)) x js 0 0‖) ∧
        runMap sem (fun _ => (2 : Fin 4)) x js 0 0 ≠ 0 ∧
        star (runMap sem (fun _ => (2 : Fin 4)) x js 0 0) * runMap sem (fun _ => (2 : Fin 4)) x js 0 1 +
          star (runMap sem (fun _ => (2 : Fin 4)) x js 1 0) *
            runMap sem (fun _ => (2 : Fin 4)) x js 1 1 = 0) := by
    intro x y
    by_cases hp : par y.2.2 = par x.2.2
    · obtain ⟨js, a1, a2, a3⟩ :=
        a_run_with_a_flat_map_reaches_every_place_of_the_helpers_parity sem h2 x y.2.1 y.2.2 hp
      exact ⟨js, fun _ => ⟨a1, a2, a3⟩⟩
    · exact ⟨[], fun h => absurd h hp⟩
  choose jsOf hjs using H
  obtain ⟨rdSide, axis, hrd, hax⟩ :=
    APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  refine ⟨jsOf, fun x y => 2 * ‖runMap sem (fun _ => (2 : Fin 4)) x (jsOf x y) 0 0‖ ^ 2,
    fun x y hp => ?_, fun s hmeet hp => ?_⟩
  · obtain ⟨-, -, -, h0, -⟩ := hjs x y hp
    exact mul_pos two_pos (pow_pos (norm_pos_iff.mpr h0) 2)
  obtain ⟨hok, hend, hm, h0, ho⟩ := hjs (s 3) (s v) hp
  have hend' : oneWorldMeets (s v) (runEnd sem (fun _ => (2 : Fin 4)) (s 3) (jsOf (s 3) (s v))) = true := by
    simp only [oneWorldMeets, decide_eq_true_eq]
    rw [hend]
    exact ⟨rfl, rfl⟩
  have hsc := flat_scaled _ hm ho
  refine ⟨fun n ψ => ?_, fun n x hx hg f e hf hf0 => ?_⟩
  · exact the_weight_on_the_paths_with_both_meetings_where_the_runs_map_is_a_multiple_of_a_unitary sem
      oneWorldMeets u v hv _ _ (fun s' => jsOf (s' 3) (s' v)) n s ψ hmeet hok hend' _ hsc
  · obtain ⟨hK, -, hT, -⟩ := every_path_of_the_try_is_told_its_map sem oneWorldMeets u v _ _
      (fun s' => jsOf (s' 3) (s' v)) n s x hx
    obtain ⟨t, e', K⟩ := x
    have hK' : K = pathMap u v t := hK
    cases t with
    | none => simp [isGate] at hg
    | undo r1 G' R => simp [isGate] at hg
    | gate r1 r2 G' R =>
      obtain ⟨hG, x', k, -, hR⟩ := hT
      obtain ⟨κ, hκ⟩ := hrd x' k
      obtain ⟨hρ, hρ0⟩ := rowAxis_flat (rdSide x' k) (axis x') (hax x')
      subst hG
      obtain ⟨c, g1, g2, -, -, hg1, hg2, hE⟩ := a_path_with_both_meetings_is_CZ_up_to_turns u v hu hv r1 r2 _ R κ
        _ _ f e (hR.trans hκ) hf hf0 hρ hρ0 hm h0 ho
      exact ⟨κ * c, g1, g2, _, hg1, hg2, by
        show K * onWay4 3 (Matrix.vecMulVec f e) = _
        rw [hK']
        exact hE⟩

/-- Row 228's reading of the good paths of the helper brought, from the walk's paths as given. -/
theorem a_good_path_of_the_helper_brought_meets_the_number_holding_a_flat_column
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u : Fin 4) (hu : u ≠ 3) (jsq : Sit × Sit → List (Fin 32))
    (hjsq : ∀ a : Sit × Sit, par a.2.2.2 = par a.1.2.2 →
      (qRun a.1 (jsq a)).2.2 = a.2.2.2 ∧ (qRun a.1 (jsq a)).2.1 = a.2.2.1 ∧ Monomial (qMap a.1 (jsq a)))
    (s : Fin 4 → Sit) (mW : Multiset (Bool × (Fin 4 → Sit) × Matrix W4 W4 ℂ))
    (hW : ∀ w ∈ mW, (∀ i, i ≠ 3 → w.2.1 i = s i) ∧ (∃ kw : M2', w.2.2 = onWay4 3 kw) ∧
      (w.1 = true → (w.2.1 3).2 = ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2))) :
    ∀ x ∈ bringM sem (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16))
        (fun s' => (jsq (s' 3, s' u)).map Fin.val) mW, x.1 = true →
      oneWorldMeets (x.2.1 u) (x.2.1 3) = true ∧
      ∃ f e : Fin 2 → ℂ, ‖f 1‖ = ‖f 0‖ ∧ f 0 ≠ 0 ∧ x.2.2 = onWay4 3 (Matrix.vecMulVec f e) := by
  obtain ⟨rdSide, axis, hrd, -⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  intro x hx ht
  unfold bringM at hx
  obtain ⟨w, hw, hxw⟩ := Multiset.mem_bind.mp hx
  obtain ⟨hOth, ⟨kw, hkw⟩, hHome⟩ := hW w hw
  by_cases htp : w.1 = true
  swap
  · rw [if_neg htp, Multiset.map_singleton, Multiset.mem_singleton] at hxw
    rw [hxw] at ht
    exact Bool.noConfusion ht
  rw [if_pos htp] at hxw
  obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp hxw
  obtain ⟨k, y, hy, rfl⟩ := mem_flatM sem _ _ _ _ w.2.1 y' hy'
  have hty : y.1 = true := ht
  have hH := hHome htp
  have hOu := hOth u hu
  have e3 : Function.update w.2.1 3 ((sem (w.2.1 3) 1).next k) 3 = (sem (w.2.1 3) 1).next k :=
    Function.update_self _ _ _
  have eu : Function.update w.2.1 3 ((sem (w.2.1 3) 1).next k) u = s u :=
    (Function.update_of_ne hu _ _).trans hOu
  have hpar2 : par ((sem (w.2.1 3) 1).next k).2.2 = par (s u).2.2 := by
    have h2' : (w.2.1 3).2.2 = APFPaper6.MarkGrid.ahead 0 (s u).2.2 := congrArg Prod.snd hH
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [APFSib.DeliverThm.xread_flips sem h1 (w.2.1 3) k, h2', APFSib.DeliverThm.par_ahead, add_assoc, h11,
      add_zero]
  obtain ⟨hO, hE, X, hX, f1, f2⟩ := after_the_reading_a_good_path_ends_at_the_number_with_a_flat_map sem h2 u hu
    jsq hjsq (Function.update w.2.1 3 ((sem (w.2.1 3) 1).next k))
    (by rw [e3, eu]; exact hpar2) y hy hty
  rw [eu] at hE
  have hyu : y.2.1 u = s u := (hO u hu).trans eu
  obtain ⟨κ, hκ⟩ := hrd (w.2.1 3) k
  obtain ⟨col, c0, hcol, hκ'⟩ : ∃ (col : Fin 2 → ℂ) (c0 : Fin 2), (∀ a, (X *ᵥ col) a = X a c0) ∧
      (sem (w.2.1 3) 1).K k = κ • Matrix.vecMulVec col
        (rowAxis (rdSide (w.2.1 3) k) (axis (w.2.1 3))) := by
    by_cases hc' : k.val = 0 ∨ k.val = 1 ∨ k.val = 4 ∨ k.val = 5
    · exact ⟨![1, 0], 0, fun a => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
        by rw [hκ, if_pos hc']⟩
    · exact ⟨![0, 1], 1, fun a => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
        by rw [hκ, if_neg hc']⟩
  refine ⟨?_, X *ᵥ col, κ • (rowAxis (rdSide (w.2.1 3) k) (axis (w.2.1 3)) ᵥ* kw), ?_, ?_, ?_⟩
  · show oneWorldMeets (y.2.1 u) (y.2.1 3) = true
    simp only [oneWorldMeets, decide_eq_true_eq]
    rw [hyu, hE]
    exact ⟨rfl, rfl⟩
  · rw [hcol 1, hcol 0, f1 1 c0, f1 0 c0]
  · rw [hcol 0]
    intro h0
    have := f1 0 c0
    rw [h0, norm_zero] at this
    exact f2 (norm_eq_zero.mp this.symm)
  · show y.2.2 * onWay4 3 ((sem (w.2.1 3) 1).K k) * w.2.2 = _
    rw [hX, hkw, APFSib.LabelTreeThm.onWay4_mul, APFSib.LabelTreeThm.onWay4_mul, hκ', Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.vecMulVec_smul]

/-- **For the one world, a round does CZ up to turns with a share set by the two numbers' situations; or it leaves
a turn of the first, or nothing, or tells with weight at most a third to the depth.** -/
theorem for_the_one_world_a_round_does_CZ_up_to_turns_with_a_share_set_by_the_two_numbers_situations
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) :
    ∃ R : ℕ → HProg sem oneWorldMeets TryTag, ∀ x0 y0 : Sit, par y0.2.2 = par x0.2.2 →
      ∃ p : ℝ, 0 < p ∧ ∀ (n : ℕ) (s : Fin 4 → Sit), s u = x0 → s v = y0 →
        ∃ m : Multiset (TryTag × (Fin 4 → Sit) × Matrix W4 W4 ℂ), HasPaths (R n) s m ∧
          (∀ x ∈ m, ∀ i, i ≠ 3 → x.2.1 i = s i) ∧
          (∀ x ∈ m, isGate x.1 = true → ∃ (c : ℂ) (g1 g2 : Fin 2 → ℂ) (X : M2'),
            (∀ a, ‖g1 a‖ = 1) ∧ (∀ a, ‖g2 a‖ = 1) ∧
            x.2.2 = c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v *
              onWay4 3 X)) ∧
          (∀ x ∈ m, isUndo x.1 = true → isTelling x.1 = false → ∃ (c : ℂ) (g : Fin 2 → ℂ) (X : M2'),
            (∀ a, ‖g a‖ = 1) ∧ x.2.2 = c • (onWay4 u (Matrix.diagonal g) * onWay4 3 X)) ∧
          (∀ x ∈ m, x.1 = TryTag.none → ∃ X : M2', x.2.2 = onWay4 3 X) ∧
          (∀ ψ : W4 → ℂ, p * wt ψ ≤ mass isGate ψ m) ∧
          (∀ ψ : W4 → ℂ, mass isTelling ψ m ≤ (1 / 3 : ℝ) ^ n * wt ψ) ∧
          (∀ ψ : W4 → ℂ, mass (fun _ : TryTag => true) ψ m = wt ψ) := by
  classical
  -- the walks, with one weight for every target (row 229)
  obtain ⟨η, hη, Hw⟩ := APFOne.HomeFixedThm.the_walk_home_on_its_helper_with_one_weight_for_every_target sem h1
    h2 oneWorldMeets 3 (Or.inr rfl)
  choose Wc hW using fun cP : Fin 3 × V3 => Hw cP.1 cP.2
  -- the runs to u
  have Hr : ∀ a : Sit × Sit, ∃ js : List (Fin 32), par a.2.2.2 = par a.1.2.2 →
      ((qRun a.1 js).2.2 = a.2.2.2 ∧ (qRun a.1 js).2.1 = a.2.2.1 ∧ Monomial (qMap a.1 js)) := by
    intro a
    by_cases hp : par a.2.2.2 = par a.1.2.2
    · obtain ⟨js, b⟩ := APFOne.ReachThm.reach a.1 a.2.2.2 hp a.2.2.1
      exact ⟨js, fun _ => b⟩
    · exact ⟨[], fun h => absurd h hp⟩
  choose jsq hjsq using Hr
  -- the try
  obtain ⟨jsOf, G, hGpos, hTry⟩ := a_try_whose_run_is_set_by_the_helper_and_the_second_number sem h1 h2 u v hu hv
  refine ⟨fun n => roundP
      (bringP sem oneWorldMeets (fun s => Wc ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2))
        (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16))
        (fun s' => (jsq (s' 3, s' u)).map Fin.val))
      (tryP sem oneWorldMeets u v hu hv (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
        (fun s' => jsOf (s' 3) (s' v)) n), fun x0 y0 hpar => ?_⟩
  -- the bringing's share
  choose g hgpos hg using fun y : Sit =>
    after_the_reading_the_good_paths_keep_a_share sem h2 u hu jsq hjsq y x0
  obtain ⟨c, hc, hcle⟩ := pos_lower
    (fun bk : (Σ b : Bool, Fin (sem (b, x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2) 1).n) =>
      g ((sem (bk.1, x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2) 1).next bk.2)) (fun _ => hgpos _)
  have hcle' : ∀ y1 : Sit, y1.2 = (x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2) →
      ∀ k : Fin (sem y1 1).n, c ≤ g ((sem y1 1).next k) := by
    intro y1 h k
    obtain ⟨b, t⟩ := y1
    dsimp only at h
    subst h
    exact hcle ⟨b, k⟩
  have hpar2 : ∀ y1 : Sit, y1.2 = (x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2) →
      ∀ k : Fin (sem y1 1).n, par ((sem y1 1).next k).2.2 = par x0.2.2 := by
    intro y1 h k
    have h2' : y1.2.2 = APFPaper6.MarkGrid.ahead 0 x0.2.2 := congrArg Prod.snd h
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [APFSib.DeliverThm.xread_flips sem h1 y1 k, h2', APFSib.DeliverThm.par_ahead, add_assoc, h11, add_zero]
  -- the try's least share over the two ways the helper may be carried
  obtain ⟨g0, hg0, hg0le⟩ := pos_lower (fun b : Bool => G (b, x0.2) y0) (fun b => hGpos (b, x0.2) y0 hpar)
  refine ⟨g0 * (c * η), mul_pos hg0 (mul_pos hc hη), fun n s hsu hsv => ?_⟩
  subst hsu
  subst hsv
  obtain ⟨ι, inst, tag, endS, K, hF, hOther, hK, hHome, hWt⟩ :=
    hW ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2) s
  obtain ⟨mW, hmW⟩ : ∃ mW : Multiset (Bool × (Fin 4 → Sit) × Matrix W4 W4 ℂ),
      mW = Finset.univ.val.map fun p => (tag p, endS p, APFTarget.kron (1 : M4) (K p)) := ⟨_, rfl⟩
  have hWpaths : HasPaths (Wc ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2)) s mW := by
    rw [hmW]
    exact paths_of_pform _ s ι tag endS K hF
  have hWfacts : ∀ w ∈ mW, (∀ i, i ≠ 3 → w.2.1 i = s i) ∧ (∃ kw : M2', w.2.2 = onWay4 3 kw) ∧
      (w.1 = true → (w.2.1 3).2 = ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2)) := by
    intro w hw
    rw [hmW] at hw
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hw
    obtain ⟨kw, hkw⟩ := hK p
    exact ⟨fun i hi => hOther p i hi, ⟨kw, by
      show APFTarget.kron (1 : M4) (K p) = _
      rw [hkw, ← APFSib.DeliverThm.onWay4_helper 3 (Or.inr rfl) kw]⟩, fun h => hHome p h⟩
  have hWshare : ∀ ψ : W4 → ℂ, η * wt ψ ≤ mass (fun t : Bool => t) ψ mW := by
    intro ψ
    rw [hmW, mass_univ]
    exact weight_of_pform tag K _ hWt ψ
  obtain ⟨mB, hmB⟩ : ∃ mB : Multiset (Bool × (Fin 4 → Sit) × Matrix W4 W4 ℂ),
      mB = bringM sem (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16))
        (fun s' => (jsq (s' 3, s' u)).map Fin.val) mW := ⟨_, rfl⟩
  have hBpaths : HasPaths (bringP sem oneWorldMeets
      (fun s => Wc ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2)) (fun _ => (2 : Fin 4))
      (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16)) (fun s' => (jsq (s' 3, s' u)).map Fin.val)) s mB := by
    rw [hmB]
    exact bring_paths sem oneWorldMeets _ _ _ _ _ s _ hWpaths
  have hBall : ∀ x ∈ mB, (∀ i, i ≠ 3 → x.2.1 i = s i) ∧ ∃ X : M2', x.2.2 = onWay4 3 X := by
    rw [hmB]
    exact every_path_of_the_helper_brought_is_on_the_helper_alone sem _ _ _ _ s mW
      (fun w hw => ⟨(hWfacts w hw).1, (hWfacts w hw).2.1⟩)
  have hBgood : ∀ x ∈ mB, x.1 = true → oneWorldMeets (x.2.1 u) (x.2.1 3) = true ∧
      ∃ f e : Fin 2 → ℂ, ‖f 1‖ = ‖f 0‖ ∧ f 0 ≠ 0 ∧ x.2.2 = onWay4 3 (Matrix.vecMulVec f e) := by
    rw [hmB]
    exact a_good_path_of_the_helper_brought_meets_the_number_holding_a_flat_column sem h1 h2 u hu jsq hjsq s mW
      hWfacts
  have hBshare : ∀ ψ : W4 → ℂ, c * η * wt ψ ≤ mass (fun t : Bool => t) ψ mB := by
    intro ψ
    rw [hmB]
    exact bring_mass_ge sem _ _ _ _ _ η c hc.le
      (fun e => (e 3).2 = ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2) ∧ e u = s u)
      (fun x hx hx1 => ⟨(hWfacts x hx).2.2 hx1, (hWfacts x hx).1 u hu⟩)
      (fun e he ψ' => flat_mass_ge sem _ _ _ _ e c (fun k ψ'' =>
        le_trans (mul_le_mul_of_nonneg_right (hcle' (e 3) he.1 k) (wt_nonneg ψ''))
          (hg ((sem (e 3) 1).next k) (Function.update e 3 ((sem (e 3) 1).next k)) (Function.update_self _ _ _)
            ((Function.update_of_ne hu _ _).trans he.2) (hpar2 (e 3) he.1 k) ψ'')) ψ')
      ψ (hWshare ψ)
  -- where a good path of the bringing ends
  have hEnd : ∀ e : Fin 4 → Sit, oneWorldMeets (e u) (e 3) = true → (∀ i, i ≠ 3 → e i = s i) →
      (e 3).2 = (s u).2 ∧ par (e v).2.2 = par (e 3).2.2 := by
    intro e hmeet hE1
    have h32 : (e 3).2 = (s u).2 := by
      rw [← hE1 u hu]
      exact (APFSib.MakeWeightThm.snd_of_meets _ _ hmeet).symm
    refine ⟨h32, ?_⟩
    rw [hE1 v hv, h32]
    exact hpar
  have hRpaths := round_paths _ _ s mB hBpaths
    (fun e => APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
      (fun s' => jsOf (s' 3) (s' v)) n e)
    (fun e => the_trys_paths sem oneWorldMeets u v hu hv _ _ _ n e)
  refine ⟨_, hRpaths, ?_, ?_, ?_, ?_, ?_, ?_, fun ψ => paths_total _ s _ hRpaths ψ⟩
  · intro x hx i hi
    obtain ⟨w, hw, h | h⟩ := mem_roundM _ _ x hx
    · obtain ⟨-, y, hy, rfl⟩ := h
      show y.2.1 i = s i
      rw [(every_path_of_the_try_is_told_its_map sem oneWorldMeets u v _ _ _ n w.2.1 y hy).2.1 i hi]
      exact (hBall w hw).1 i hi
    · obtain ⟨-, rfl⟩ := h
      exact (hBall w hw).1 i hi
  · intro x hx hgx
    obtain ⟨w, hw, h | h⟩ := mem_roundM _ _ x hx
    · obtain ⟨hw1, y, hy, rfl⟩ := h
      obtain ⟨hmeet, f, e0, hf, hf0, hwm⟩ := hBgood w hw hw1
      obtain ⟨-, hpe⟩ := hEnd w.2.1 hmeet (hBall w hw).1
      obtain ⟨c', g1, g2, y', hg1, hg2, hEq⟩ := (hTry w.2.1 hmeet hpe).2 n y hy hgx f e0 hf hf0
      refine ⟨c', g1, g2, Matrix.vecMulVec y' e0, hg1, hg2, ?_⟩
      show y.2.2 * w.2.2 = _
      rw [hwm]
      exact hEq
    · obtain ⟨-, rfl⟩ := h
      simp [after, isGate] at hgx
  · intro x hx hux htx
    obtain ⟨w, hw, h | h⟩ := mem_roundM _ _ x hx
    · obtain ⟨hw1, y, hy, rfl⟩ := h
      obtain ⟨-, f, e0, hf, hf0, hwm⟩ := hBgood w hw hw1
      obtain ⟨c', g', y', hg', hEq⟩ :=
        for_the_one_world_a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn sem h1
          oneWorldMeets u v hu (fun _ => (2 : Fin 4)) _ n w.2.1 y hy hux htx f e0 hf hf0
      refine ⟨c', g', Matrix.vecMulVec y' e0, hg', ?_⟩
      show y.2.2 * w.2.2 = _
      rw [hwm]
      exact hEq
    · obtain ⟨-, rfl⟩ := h
      simp [after, isUndo] at hux
  · intro x hx hnx
    obtain ⟨w, hw, h | h⟩ := mem_roundM _ _ x hx
    · obtain ⟨hw1, y, hy, rfl⟩ := h
      obtain ⟨hmeet, -⟩ := hBgood w hw hw1
      exact absurd hnx
        ((every_path_of_the_try_is_told_its_map sem oneWorldMeets u v _ _ _ n w.2.1 y hy).2.2.2 hmeet)
    · obtain ⟨-, rfl⟩ := h
      obtain ⟨-, X, hX⟩ := hBall w hw
      exact ⟨X, by
        show (1 : Matrix W4 W4 ℂ) * w.2.2 = _
        rw [Matrix.one_mul, hX]⟩
  · intro ψ
    exact round_share_ge isGate mB _ (c * η) g0 hg0.le
      (fun e => oneWorldMeets (e u) (e 3) = true ∧ ∀ i, i ≠ 3 → e i = s i)
      (fun x hx hx1 => ⟨(hBgood x hx hx1).1, (hBall x hx).1⟩)
      (fun e he ψ' => by
        obtain ⟨hmeet, hE1⟩ := he
        obtain ⟨h32, hpe⟩ := hEnd e hmeet hE1
        rw [(hTry e hmeet hpe).1 n ψ']
        refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg ψ')
        have hGe : G (e 3) (e v) = G ((e 3).1, (s u).2) (s v) := by
          rw [hE1 v hv]
          exact congrArg (fun z => G z (s v)) (Prod.ext rfl h32)
        rw [hGe]
        exact hg0le (e 3).1)
      ψ (hBshare ψ)
  · intro ψ
    exact round_share_le isTelling rfl mB _ ((1 / 3 : ℝ) ^ n) (by positivity)
      (fun e ψ' => for_the_one_world_the_trys_paths_whose_reading_tells_weigh_at_most_a_third_to_the_depth_of_undo
        sem h1 h2 oneWorldMeets u v _ n e ψ') ψ (paths_total _ s mB hBpaths ψ)

end APFSib.OneWorldRoundThm

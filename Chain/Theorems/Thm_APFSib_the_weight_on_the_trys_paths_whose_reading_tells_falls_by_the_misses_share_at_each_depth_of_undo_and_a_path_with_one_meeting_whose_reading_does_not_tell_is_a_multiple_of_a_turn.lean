/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_weight_on_the_trys_paths_whose_reading_tells_falls_by_the_misses_share_at_each_depth_of_undo_and_a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn
title: The weight on the try's paths whose reading tells falls by the misses' share at each depth of undo; and a
 path with one meeting whose reading does not tell is a multiple of a turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:11 Pacific: "Proceed", to this seat's line on the builder's kinds row and the
 undo's weight. Rows 221 and 223 (the try, its paths, mass, quiet_row,
 a_path_with_one_meeting_read_quietly_is_a_turn); row 227's wt_nonneg; this pass's isTelling.
status: PROVED, for all instruments and every rule of meeting, from four hypotheses on a kind of maps that are
 named in the statement. It asks nothing of any world.
statement: in words. Number 3 is the helper. Kd is a kind of maps; succ picks out some branches of the act q; θ is
 a number not below nought. The four hypotheses: (i) one is of the kind; (ii) every branch map of q times a map of
 the kind is of the kind; (iii) where the reading r is not quiet after a map G of the kind, after every branch succ
 picks out it is quiet, at that branch's next situation, after that branch's map times G; (iv) at every situation
 the branches succ does not pick out keep at most θ of every vector.
 1. (telling_undo) A tag with one meeting is telling just when some row of R after G has entries of two sizes.
 2. (read_quiet_mass, read_mass_le, read_gate_telling) Where the reading is quiet after G its paths have no
    telling weight; anywhere they have at most the vector's weight; a reading told both meetings has none.
 3. (undo_quiet_mass, undo_mass_le) Where the reading is quiet the undo has no telling weight; and under (ii) to
    (iv), from a map of the kind, the undo of depth n has telling weight at most θ to the n times the vector's.
 4. (follow_mass_le) A run followed keeps a bound that holds, for maps of the kind, at its end and off it.
 5. (the_weight_on_the_trys_paths_whose_reading_tells) Under (i) to (iv), the try of depth n has telling weight at
    most θ to the n times the vector's weight, from every situation, for every run.
 6. (a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn) Let R be a multiple of a column y,
    not nought, beside a row. A path with one meeting whose tag is not telling, after a helper holding a column
    with entries of one size, the first not nought, is a multiple of a turn of u beside the column y and the
    helper's old row.
note: In item 6 the multiple may be nought; then the path weighs nothing. Nothing here says the four hypotheses
 hold in any world; for the one world that is this pass's other file, on the builder's kinds row. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTagsOfPathsWithOneMeetingWhoseReadingTellsItsBranchMapAfterTheHeldMapHavingARowWithEntriesOfTwoSizes
import Theorems.Thm_APFSib_the_helper_brought_has_the_paths_its_steps_build_a_good_path_is_the_runs_map_after_the_success_and_the_reading_on_the_helper_alone_and_the_good_paths_keep_a_share_of_every_vector

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneTryThm APFSib.TryPaths APFSib.TryPathsThm APFSib.FlatHelperThm APFSib.Telling

namespace APFSib.UndoWeightThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-! ## 1. Telling tags and the reading -/

theorem telling_undo (b : Bool) (G R : M2') :
    isTelling (TryTag.undo b G R) = true ↔ ¬ ∀ a : Fin 2, ‖(R * G) a 1‖ = ‖(R * G) a 0‖ := by
  simp only [isTelling, decide_eq_true_eq]

/-- Where the reading is quiet after `G`, its paths have no telling weight. -/
theorem read_quiet_mass (r : ∀ x : S, A x) (b : Bool) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ)
    (hq : Quiet sem r (s 3) G) :
    mass isTelling ψ (readM sem r (fun G' R s'' => {(TryTag.undo b G' R, s'', 1)}) G s) = 0 := by
  simp only [readM, mass_sum, mass_after, mass_single]
  refine Finset.sum_eq_zero (fun k _ => if_neg (fun h => ?_))
  exact (telling_undo b G _).mp h (fun a => hq k a)

/-- The reading's paths have at most the vector's weight as telling weight. -/
theorem read_mass_le (r : ∀ x : S, A x) (b : Bool) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ) :
    mass isTelling ψ (readM sem r (fun G' R s'' => {(TryTag.undo b G' R, s'', 1)}) G s) ≤ wt ψ := by
  simp only [readM, mass_sum, mass_after, mass_single]
  refine le_trans (Finset.sum_le_sum (g := fun k => wt (onWay4 3 ((sem (s 3) (r (s 3))).K k) *ᵥ ψ))
    (fun k _ => ?_)) (le_of_eq (wt_sum_one _ (inst_sum _ _) ψ))
  split_ifs
  · exact le_refl _
  · exact wt_nonneg _

/-- A reading told both meetings has no telling weight. -/
theorem read_gate_telling (r : ∀ x : S, A x) (b1 b2 : Bool) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ) :
    mass isTelling ψ (readM sem r (fun G' R s'' => {(TryTag.gate b1 b2 G' R, s'', 1)}) G s) = 0 := by
  simp only [readM, mass_sum, mass_after, mass_single, isTelling]
  simp

/-! ## 2. The undo -/

/-- Where the reading is quiet, the undo has no telling weight. -/
theorem undo_quiet_mass (q r : ∀ x : S, A x) (b : Bool) (n : ℕ) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ)
    (hq : Quiet sem r (s 3) G) :
    mass isTelling ψ (undoM sem q r (fun G' R s'' => {(TryTag.undo b G' R, s'', 1)}) n G s) = 0 := by
  cases n with
  | zero => exact read_quiet_mass r b G s ψ hq
  | succ n =>
    simp only [undoM, if_pos hq]
    exact read_quiet_mass r b G s ψ hq

/-- **The undo's telling weight.** From a map of the kind, the undo of depth `n` has telling weight at most `θ` to
the `n` times the vector's weight. -/
theorem undo_mass_le (q r : ∀ x : S, A x) (b : Bool) (Kd : M2' → Prop)
    (succ : ∀ x : S, Fin (sem x (q x)).n → Bool) (θ : ℝ) (hθ : 0 ≤ θ)
    (hkept : ∀ (x : S) (j : Fin (sem x (q x)).n) (G : M2'), Kd G → Kd ((sem x (q x)).K j * G))
    (hsucc : ∀ (x : S) (G : M2'), Kd G → ¬ Quiet sem r x G → ∀ j : Fin (sem x (q x)).n, succ x j = true →
      Quiet sem r ((sem x (q x)).next j) ((sem x (q x)).K j * G))
    (hmiss : ∀ (x : S) (ψ : W4 → ℂ), (∑ j : Fin (sem x (q x)).n,
      if succ x j = true then 0 else wt (onWay4 3 ((sem x (q x)).K j) *ᵥ ψ)) ≤ θ * wt ψ) :
    ∀ (n : ℕ) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ), Kd G →
      mass isTelling ψ (undoM sem q r (fun G' R s'' => {(TryTag.undo b G' R, s'', 1)}) n G s) ≤
        θ ^ n * wt ψ := by
  intro n
  induction n with
  | zero =>
    intro G s ψ _
    rw [pow_zero, one_mul]
    exact read_mass_le r b G s ψ
  | succ n ih =>
    intro G s ψ hG
    by_cases hq : Quiet sem r (s 3) G
    · rw [undo_quiet_mass q r b (n + 1) G s ψ hq]
      exact mul_nonneg (pow_nonneg hθ _) (wt_nonneg ψ)
    · simp only [undoM, if_neg hq, mass_sum, mass_after]
      refine le_trans (Finset.sum_le_sum (g := fun j => θ ^ n *
        (if succ (s 3) j = true then 0 else wt (onWay4 3 ((sem (s 3) (q (s 3))).K j) *ᵥ ψ)))
        (fun j _ => ?_)) ?_
      · show _ ≤ θ ^ n * (if succ (s 3) j = true then 0 else wt (onWay4 3 ((sem (s 3) (q (s 3))).K j) *ᵥ ψ))
        by_cases hs : succ (s 3) j = true
        · rw [if_pos hs, mul_zero]
          exact le_of_eq (undo_quiet_mass q r b n _ _ _
            (by rw [Function.update_self]; exact hsucc (s 3) G hG hq j hs))
        · rw [if_neg hs]
          exact ih _ _ _ (hkept (s 3) j G hG)
      · rw [← Finset.mul_sum, pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmiss (s 3) ψ) (pow_nonneg hθ n)

/-! ## 3. The run and the try -/

/-- A run followed keeps a bound that holds, for maps of the kind, at its end and off it. -/
theorem follow_mass_le {T : Type} (sel : T → Bool) (q : ∀ x : S, A x) (Kd : M2' → Prop) (c : ℝ)
    (finM offM : M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hkept : ∀ (x : S) (j : Fin (sem x (q x)).n) (G : M2'), Kd G → Kd ((sem x (q x)).K j * G))
    (hfin : ∀ (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ), Kd G → mass sel ψ (finM G s) ≤ c * wt ψ)
    (hoff : ∀ (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ), Kd G → mass sel ψ (offM G s) ≤ c * wt ψ) :
    ∀ (js : List ℕ) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ), Kd G →
      mass sel ψ (followM sem q finM offM js G s) ≤ c * wt ψ := by
  intro js
  induction js with
  | nil =>
    intro G s ψ hG
    exact hfin G s ψ hG
  | cons j js ih =>
    intro G s ψ hG
    simp only [followM, mass_sum, mass_after]
    refine le_trans (Finset.sum_le_sum (g := fun j' => c * wt (onWay4 3 ((sem (s 3) (q (s 3))).K j') *ᵥ ψ))
      (fun j' _ => ?_)) (le_of_eq ?_)
    · split_ifs
      · exact ih _ _ _ (hkept _ _ _ hG)
      · exact hoff _ _ _ (hkept _ _ _ hG)
    · rw [← Finset.mul_sum, wt_sum_one _ (inst_sum _ _) ψ]

/-- **The weight on the try's paths whose reading tells.** Under the four hypotheses, the try of depth `n` has
telling weight at most `θ` to the `n` times the vector's weight. -/
theorem the_weight_on_the_trys_paths_whose_reading_tells (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (u v : Fin 4) (q r : ∀ x : S, A x) (js : (Fin 4 → S) → List ℕ) (Kd : M2' → Prop)
    (succ : ∀ x : S, Fin (sem x (q x)).n → Bool) (θ : ℝ) (hθ : 0 ≤ θ) (hone : Kd 1)
    (hkept : ∀ (x : S) (j : Fin (sem x (q x)).n) (G : M2'), Kd G → Kd ((sem x (q x)).K j * G))
    (hsucc : ∀ (x : S) (G : M2'), Kd G → ¬ Quiet sem r x G → ∀ j : Fin (sem x (q x)).n, succ x j = true →
      Quiet sem r ((sem x (q x)).next j) ((sem x (q x)).K j * G))
    (hmiss : ∀ (x : S) (ψ : W4 → ℂ), (∑ j : Fin (sem x (q x)).n,
      if succ x j = true then 0 else wt (onWay4 3 ((sem x (q x)).K j) *ᵥ ψ)) ≤ θ * wt ψ)
    (n : ℕ) (s : Fin 4 → S) (ψ : W4 → ℂ) :
    mass isTelling ψ (APFSib.TryPaths.tryM sem meets u v q r js n s) ≤ θ ^ n * wt ψ := by
  have hnn : ∀ ψ' : W4 → ℂ, 0 ≤ θ ^ n * wt ψ' := fun ψ' => mul_nonneg (pow_nonneg hθ n) (wt_nonneg ψ')
  have hundo : ∀ (b : Bool) (G : M2') (s' : Fin 4 → S) (ψ' : W4 → ℂ), Kd G →
      mass isTelling ψ' (undoM sem q r (fun G' R s'' => {(TryTag.undo b G' R, s'', 1)}) n G s') ≤
        θ ^ n * wt ψ' :=
    fun b G s' ψ' hG => undo_mass_le q r b Kd succ θ hθ hkept hsucc hmiss n G s' ψ' hG
  unfold APFSib.TryPaths.tryM
  by_cases hm : meets (s u) (s 3) = true
  · rw [if_pos hm, mass_sum]
    refine le_trans (Finset.sum_le_sum (g := fun r1 : Fin 2 =>
      θ ^ n * wt (meetK4 u 3 (decide (r1 = 0)) *ᵥ ψ)) (fun r1 _ => ?_)) (le_of_eq ?_)
    · rw [mass_after]
      refine follow_mass_le isTelling q Kd (θ ^ n) _ _ hkept (fun G s' ψ' hG => ?_)
        (fun G s' ψ' hG => hundo _ G s' ψ' hG) (js s) 1 s _ hone
      by_cases hv : meets (s' v) (s' 3) = true
      · simp only [if_pos hv, mass_sum, mass_after, read_gate_telling, Finset.sum_const_zero]
        exact hnn ψ'
      · simp only [if_neg hv]
        exact hundo _ G s' ψ' hG
    · rw [← Finset.mul_sum, wt_sum_one _ (meet_sum u 3) ψ]
  · rw [if_neg hm, mass_single, if_neg (by simp [isTelling])]
    exact hnn ψ

/-! ## 4. A path whose reading does not tell -/

/-- **A path with one meeting whose reading does not tell is a multiple of a turn.** -/
theorem a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn (u v : Fin 4) (hu : u ≠ 3)
    (r1 : Bool) (G R : M2') (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (a0 : Fin 2) (hy : y a0 ≠ 0)
    (hR : R = κ • Matrix.vecMulVec y ρ) (ht : isTelling (TryTag.undo r1 G R) = false)
    (hf : ‖f 1‖ = ‖f 0‖) (hf0 : f 0 ≠ 0) :
    ∃ (c : ℂ) (g : Fin 2 → ℂ), (∀ x, ‖g x‖ = 1) ∧
      pathMap u v (TryTag.undo r1 G R) * onWay4 3 (Matrix.vecMulVec f e) =
        c • (onWay4 u (Matrix.diagonal g) * onWay4 3 (Matrix.vecMulVec y e)) := by
  have hrow : ∀ a : Fin 2, ‖(R * G) a 1‖ = ‖(R * G) a 0‖ := by
    by_contra hc
    have h := (telling_undo r1 G R).mpr hc
    rw [ht] at h
    exact Bool.noConfusion h
  by_cases hκ : κ = 0
  · refine ⟨0, fun _ => 1, fun _ => norm_one, ?_⟩
    have hR0 : R = (0 : ℂ) • (1 : M2') := by rw [hR, hκ, zero_smul, zero_smul]
    simp only [pathMap]
    rw [hR0, APFSib.OneHelperThm.onWay4_smul, zero_smul, zero_mul, zero_mul, zero_mul, zero_smul]
  · have hq : ‖(ρ ᵥ* G) 1‖ = ‖(ρ ᵥ* G) 0‖ :=
      quiet_row κ y ρ G a0 hκ hy (by rw [← hR]; exact hrow a0)
    by_cases h0 : (ρ ᵥ* G) 0 = 0
    · have h1 : (ρ ᵥ* G) 1 = 0 := by
        rw [h0, norm_zero] at hq
        exact norm_eq_zero.mp hq
      have hz : ρ ᵥ* G = 0 := by
        funext b
        fin_cases b
        · exact h0
        · exact h1
      refine ⟨0, fun _ => 1, fun _ => norm_one, ?_⟩
      have hRG : R * G = (0 : ℂ) • (1 : M2') := by
        rw [hR, Matrix.smul_mul, Matrix.vecMulVec_mul, hz, zero_smul]
        ext i j
        simp
      simp only [pathMap]
      rw [APFSib.LabelTreeThm.onWay4_mul, hRG, APFSib.OneHelperThm.onWay4_smul, zero_smul, zero_mul, zero_mul,
        zero_smul]
    · have hs : ‖(ρ ᵥ* G) 1 * f 1‖ = ‖(ρ ᵥ* G) 0 * f 0‖ := by rw [norm_mul, norm_mul, hq, hf]
      obtain ⟨c, g, -, -, hg, hE⟩ := a_path_with_one_meeting_read_quietly_is_a_turn u v hu r1 G R κ y ρ f e hR hs
        (mul_ne_zero h0 hf0)
      exact ⟨κ * c, g, hg, hE⟩

end APFSib.UndoWeightThm

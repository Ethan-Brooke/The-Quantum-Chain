/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_the_helper_is_brought_to_a_number_holding_a_column_with_entries_of_one_size_and_its_good_paths_keep_a_share_above_nought_set_by_that_numbers_situation
title: For the one world, the helper is brought to a number holding a column with entries of one size, and its
 good paths keep a share above nought set by that number's situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:44 Pacific: "Proceed", to this seat's line "Next I type the bridge, then the
 helper brought flat to u." This pass's bridge and helper brought. Row 224 (mono_flat, flat_scaled, run_bridge).
 Row 202 as read on sem (quarter_success_flat_sem). This seat's xread_flips, quarter_keeps, par_ahead and
 onWay4_helper. The builder's walk home on its helper (pass 321, row 222), his reach (pass 309) and his
 the_x_reading_leaves_a_corner_read_on_a_unit_axis (pass 314).
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, under the
 one world's rule of meeting.
statement: in words. Number 3 is the helper; u is a number other than 3.
 1. (pos_lower) Finitely many numbers above nought have a number above nought below them all.
 2. (a_success_then_a_run_with_a_monomial_map_is_flat) After a success of the quarter word, a run whose world map
    is monomial can be followed, ends where the world's run ends, and its map after the success's is flat with
    orthogonal columns.
 3. (after_the_reading_a_good_path_ends_at_the_number_with_a_flat_map) Where the helper's place has u's parity,
    every good path of flat2M leaves the other numbers where they were, ends with the helper at u's context and
    place, and its map is a flat map on the helper alone.
 4. (after_the_reading_the_good_paths_keep_a_share) For each situation y of the helper and x0 of u there is g
    above nought, such that where the helper is at y, u is at x0 and their places share a parity, the good paths
    of flat2M keep at least g of every vector.
 5. (for_the_one_world_the_helper_is_brought_to_a_number_holding_a_column_with_entries_of_one_size) There are a
    walk and runs such that for each situation x0 of u there is c above nought, and wherever u is at x0 the
    helper brought has paths m with: (a) every good path leaves every number but the helper where it was, ends
    with the helper meeting u, and its map is a column with entries of one size, not nought, beside a row, on the
    helper alone; (b) the good paths keep at least c of every vector.
note: c is one number for every start of the helper and of the other two numbers. It depends on u's situation:
 through the walk home's weight for the place beside u, and through the least of the sixteen run weights after
 the reading. Nothing here says c is one number for every situation of u. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_helper_brought_has_the_paths_its_steps_build_a_good_path_is_the_runs_map_after_the_success_and_the_reading_on_the_helper_alone_and_the_good_paths_keep_a_share_of_every_vector
import Theorems.Thm_APFSib_for_the_one_world_a_run_with_a_flat_map_reaches_every_place_of_the_helpers_parity_so_a_try_comes_through_both_meetings_with_a_chance_above_nought_and_there_does_CZ_up_to_turns
import Theorems.Thm_APFOne_the_walk_home_with_each_paths_map_one_on_the_other_helper_beside_a_map_on_the_walker
import Theorems.Thm_APFSib_the_making_as_a_helper_program_has_a_form_at_every_situation_its_paths_told_a_resource_are_rank_one_onto_it_and_for_the_one_world_the_resource_is_flat

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Reach APFOne.Parity APFSib.ResRetry APFPaper6.TurnRule3 APFSib.BridgeThm APFSib.FlatHelper
  APFSib.FlatHelperThm APFSib.OneWorldTryThm

namespace APFSib.OneWorldBringThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Finitely many numbers above nought have a number above nought below them all. -/
theorem pos_lower {ι : Type} [Fintype ι] (g : ι → ℝ) (h : ∀ i, 0 < g i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ g i := by
  by_cases hne : Nonempty ι
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ g ⟨hne.some, Finset.mem_univ _⟩
    exact ⟨g i0, h i0, fun i => hi0 i (Finset.mem_univ i)⟩
  · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hne⟩

/-- After a success of the quarter word, a run whose world map is monomial can be followed, ends where the world's
run ends, and its map after the success's is flat with orthogonal columns. -/
theorem a_success_then_a_run_with_a_monomial_map_is_flat (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (y : Sit) (j : Fin (sem y 2).n) (hj : j.val < 16) (js : List (Fin 32))
    (hm : Monomial (qMap ((sem y 2).next j) js)) :
    RunOK sem (fun _ => (2 : Fin 4)) ((sem y 2).next j) (js.map Fin.val) ∧
    runEnd sem (fun _ => (2 : Fin 4)) ((sem y 2).next j) (js.map Fin.val) = qRun ((sem y 2).next j) js ∧
    ∃ X : M2', X = runMap sem (fun _ => (2 : Fin 4)) ((sem y 2).next j) (js.map Fin.val) * (sem y 2).K j ∧
      (∀ a b, ‖X a b‖ = ‖X 0 0‖) ∧ X 0 0 ≠ 0 ∧ star (X 0 0) * X 0 1 + star (X 1 0) * X 1 1 = 0 := by
  obtain ⟨b1, b2, b3⟩ := run_bridge sem h2 js ((sem y 2).next j)
  obtain ⟨r, hr⟩ := APFSib.FrameThm.qMap_scaled ((sem y 2).next j) js
  have hs := APFSib.FrameThm.mono_scaled_sizes _ hm r hr
  obtain ⟨q1, q2, q3⟩ := APFSib.MakeProgThm.quarter_success_flat_sem sem h2 y j hj
  refine ⟨b1, b2, _, rfl, ?_⟩
  rw [b3]
  exact mono_flat _ _ hm hs q1 q2 q3

/-- Where the helper's place has `u`'s parity, every good path of `flat2M` leaves the other numbers where they
were, ends with the helper at `u`'s context and place, and its map is a flat map on the helper alone. -/
theorem after_the_reading_a_good_path_ends_at_the_number_with_a_flat_map (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u : Fin 4) (hu : u ≠ 3) (jsq : Sit × Sit → List (Fin 32))
    (hjsq : ∀ a : Sit × Sit, par a.2.2.2 = par a.1.2.2 →
      (qRun a.1 (jsq a)).2.2 = a.2.2.2 ∧ (qRun a.1 (jsq a)).2.1 = a.2.2.1 ∧ Monomial (qMap a.1 (jsq a)))
    (s2 : Fin 4 → Sit) (hp : par (s2 3).2.2 = par (s2 u).2.2) :
    ∀ y ∈ flat2M sem (fun _ => (2 : Fin 4)) (fun _ j => decide (j.val < 16))
        (fun s' => (jsq (s' 3, s' u)).map Fin.val) s2, y.1 = true →
      (∀ i, i ≠ 3 → y.2.1 i = s2 i) ∧ (y.2.1 3).2 = (s2 u).2 ∧
      ∃ X : M2', y.2.2 = onWay4 3 X ∧ (∀ a b, ‖X a b‖ = ‖X 0 0‖) ∧ X 0 0 ≠ 0 := by
  intro y hy ht
  obtain ⟨hO, X, hX, hG⟩ := flat2_all sem (fun _ => (2 : Fin 4)) (fun _ j => decide (j.val < 16))
    (fun s' => (jsq (s' 3, s' u)).map Fin.val) s2 y hy
  obtain ⟨j, hsj, hXe, hend⟩ := hG ht
  have hj : j.val < 16 := of_decide_eq_true hsj
  have hk := APFSib.DeliverThm.quarter_keeps sem h2 (s2 3) j
  have hpar : par (s2 u).2.2 = par ((sem (s2 3) 2).next j).2.2 := by rw [hk, hp]
  obtain ⟨e1, e2, hm⟩ := hjsq ((sem (s2 3) 2).next j, s2 u) hpar
  obtain ⟨-, c2, X', hX', f1, f2, -⟩ :=
    a_success_then_a_run_with_a_monomial_map_is_flat sem h2 (s2 3) j hj _ hm
  have e3 : Function.update s2 3 ((sem (s2 3) 2).next j) 3 = (sem (s2 3) 2).next j := Function.update_self _ _ _
  have eu : Function.update s2 3 ((sem (s2 3) 2).next j) u = s2 u := Function.update_of_ne hu _ _
  simp only [e3, eu] at hXe hend
  have hXX : X' = X := hX'.trans hXe.symm
  subst hXX
  refine ⟨hO, ?_, X', hX, f1, f2⟩
  rw [hend, c2]
  exact Prod.ext e2 e1

/-- For each situation `y` of the helper and `x0` of `u` there is `g` above nought, such that where the helper is
at `y`, `u` is at `x0` and their places share a parity, the good paths of `flat2M` keep at least `g` of every
vector. -/
theorem after_the_reading_the_good_paths_keep_a_share (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u : Fin 4) (hu : u ≠ 3) (jsq : Sit × Sit → List (Fin 32))
    (hjsq : ∀ a : Sit × Sit, par a.2.2.2 = par a.1.2.2 →
      (qRun a.1 (jsq a)).2.2 = a.2.2.2 ∧ (qRun a.1 (jsq a)).2.1 = a.2.2.1 ∧ Monomial (qMap a.1 (jsq a)))
    (y x0 : Sit) :
    ∃ g : ℝ, 0 < g ∧ ∀ s2 : Fin 4 → Sit, s2 3 = y → s2 u = x0 → par y.2.2 = par x0.2.2 →
      ∀ ψ : W4 → ℂ, g * wt ψ ≤ mass (fun t : Bool => t) ψ
        (flat2M sem (fun _ => (2 : Fin 4)) (fun _ j => decide (j.val < 16))
          (fun s' => (jsq (s' 3, s' u)).map Fin.val) s2) := by
  by_cases hp : par y.2.2 = par x0.2.2
  swap
  · exact ⟨1, one_pos, fun _ _ _ h => absurd h hp⟩
  obtain ⟨e, -⟩ := APFSib.MakeWeightThm.raw_transport (sem y 2) _ (h2 y)
  have hpos : 0 < (sem y 2).n := by
    rw [e]
    exact Nat.zero_lt_succ 31
  have hk := APFSib.DeliverThm.quarter_keeps sem h2 y ⟨0, hpos⟩
  have hpar : par x0.2.2 = par ((sem y 2).next ⟨0, hpos⟩).2.2 := by rw [hk, hp]
  obtain ⟨-, -, hm⟩ := hjsq ((sem y 2).next ⟨0, hpos⟩, x0) hpar
  obtain ⟨b1, -, X, hX, f1, f2, f3⟩ :=
    a_success_then_a_run_with_a_monomial_map_is_flat sem h2 y ⟨0, hpos⟩ (Nat.zero_lt_succ 15) _ hm
  have hsc := flat_scaled X f1 f3
  refine ⟨2 * ‖X 0 0‖ ^ 2, mul_pos two_pos (pow_pos (norm_pos_iff.mpr f2) 2), fun s2 h3 hu2 _ ψ => ?_⟩
  subst h3
  subst hu2
  refine flat2_mass_ge sem (fun _ => (2 : Fin 4)) (fun _ j => decide (j.val < 16))
    (fun s' => (jsq (s' 3, s' u)).map Fin.val) s2 ψ ⟨0, hpos⟩ (decide_eq_true (Nat.zero_lt_succ 15)) ?_ _ ?_
  · simp only [Function.update_self, Function.update_of_ne hu]
    exact b1
  · simp only [Function.update_self, Function.update_of_ne hu]
    rw [← hX]
    exact hsc

/-- **For the one world, the helper is brought to a number holding a column with entries of one size, and its good
paths keep a share above nought set by that number's situation.** -/
theorem for_the_one_world_the_helper_is_brought_to_a_number_holding_a_column_with_entries_of_one_size
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u : Fin 4) (hu : u ≠ 3) :
    ∃ (W : (Fin 4 → Sit) → HProg sem oneWorldMeets Bool) (js1 : (Fin 4 → Sit) → List ℕ),
      ∀ x0 : Sit, ∃ c : ℝ, 0 < c ∧ ∀ s : Fin 4 → Sit, s u = x0 →
        ∃ m : Multiset (Bool × (Fin 4 → Sit) × Matrix W4 W4 ℂ),
          HasPaths (bringP sem oneWorldMeets W (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
            (fun _ j => decide (j.val < 16)) js1) s m ∧
          (∀ x ∈ m, x.1 = true → (∀ i, i ≠ 3 → x.2.1 i = s i) ∧
            oneWorldMeets (x.2.1 u) (x.2.1 3) = true ∧
            ∃ f e : Fin 2 → ℂ, ‖f 1‖ = ‖f 0‖ ∧ f 0 ≠ 0 ∧ x.2.2 = onWay4 3 (Matrix.vecMulVec f e)) ∧
          ∀ ψ : W4 → ℂ, c * wt ψ ≤ mass (fun t : Bool => t) ψ m := by
  classical
  choose η Wc hη hW using fun cP : Fin 3 × V3 =>
    APFOne.HomeOnThm.the_walk_home_on_its_helper sem h1 h2 oneWorldMeets 3 (Or.inr rfl) cP.1 cP.2
  have Hr : ∀ a : Sit × Sit, ∃ js : List (Fin 32), par a.2.2.2 = par a.1.2.2 →
      ((qRun a.1 js).2.2 = a.2.2.2 ∧ (qRun a.1 js).2.1 = a.2.2.1 ∧ Monomial (qMap a.1 js)) := by
    intro a
    by_cases hp : par a.2.2.2 = par a.1.2.2
    · obtain ⟨js, b⟩ := APFOne.ReachThm.reach a.1 a.2.2.2 hp a.2.2.1
      exact ⟨js, fun _ => b⟩
    · exact ⟨[], fun h => absurd h hp⟩
  choose jsq hjsq using Hr
  obtain ⟨rdSide, axis, hrd, -⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  refine ⟨fun s => Wc ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2),
    fun s' => (jsq (s' 3, s' u)).map Fin.val, fun x0 => ?_⟩
  -- the share after the reading, and the least of the sixteen
  choose g hgpos hg using fun y : Sit =>
    after_the_reading_the_good_paths_keep_a_share sem h2 u hu jsq hjsq y x0
  obtain ⟨c, hc, hcle⟩ := pos_lower
    (fun bk : (Σ b : Bool, Fin (sem (b, x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2) 1).n) =>
      g ((sem (bk.1, x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2) 1).next bk.2)) (fun _ => hgpos _)
  have hcle' : ∀ y0 : Sit, y0.2 = (x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2) →
      ∀ k : Fin (sem y0 1).n, c ≤ g ((sem y0 1).next k) := by
    intro y0 h k
    obtain ⟨b, t⟩ := y0
    dsimp only at h
    subst h
    exact hcle ⟨b, k⟩
  have hpar2 : ∀ y0 : Sit, y0.2 = (x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2) →
      ∀ k : Fin (sem y0 1).n, par ((sem y0 1).next k).2.2 = par x0.2.2 := by
    intro y0 h k
    have h2' : y0.2.2 = APFPaper6.MarkGrid.ahead 0 x0.2.2 := congrArg Prod.snd h
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [APFSib.DeliverThm.xread_flips sem h1 y0 k, h2', APFSib.DeliverThm.par_ahead, add_assoc, h11, add_zero]
  refine ⟨c * η (x0.2.1, APFPaper6.MarkGrid.ahead 0 x0.2.2), mul_pos hc (hη _), fun s hs => ?_⟩
  subst hs
  obtain ⟨ι, inst, tag, endS, K, hF, hOther, hK, hHome, hWt⟩ :=
    hW ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2) s
  refine ⟨bringM sem (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16))
      (fun s' => (jsq (s' 3, s' u)).map Fin.val)
      (Finset.univ.val.map fun p => (tag p, endS p, APFTarget.kron (1 : M4) (K p))), ?_, ?_, ?_⟩
  · exact bring_paths sem oneWorldMeets _ _ _ _ _ s _ (paths_of_pform _ s ι tag endS K hF)
  · intro x hx ht
    unfold bringM at hx
    obtain ⟨w, hw, hxw⟩ := Multiset.mem_bind.mp hx
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hw
    dsimp only at hxw
    by_cases htp : tag p = true
    swap
    · rw [if_neg htp, Multiset.map_singleton, Multiset.mem_singleton] at hxw
      rw [hxw] at ht
      exact Bool.noConfusion ht
    rw [if_pos htp] at hxw
    obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp hxw
    obtain ⟨k, y, hy, rfl⟩ := mem_flatM sem _ _ _ _ (endS p) y' hy'
    have hty : y.1 = true := ht
    have hH := hHome p htp
    have hOu := hOther p u hu
    have e3 : Function.update (endS p) 3 ((sem (endS p 3) 1).next k) 3 = (sem (endS p 3) 1).next k :=
      Function.update_self _ _ _
    have eu : Function.update (endS p) 3 ((sem (endS p 3) 1).next k) u = s u :=
      (Function.update_of_ne hu _ _).trans hOu
    obtain ⟨hO, hE, X, hX, f1, f2⟩ := after_the_reading_a_good_path_ends_at_the_number_with_a_flat_map sem h2 u hu
      jsq hjsq (Function.update (endS p) 3 ((sem (endS p 3) 1).next k))
      (by rw [e3, eu]; exact hpar2 (endS p 3) hH k) y hy hty
    rw [eu] at hE
    have hyu : y.2.1 u = s u := (hO u hu).trans eu
    obtain ⟨kw, hkw⟩ := hK p
    obtain ⟨κ, hκ⟩ := hrd (endS p 3) k
    obtain ⟨col, c0, hcol, hκ'⟩ : ∃ (col : Fin 2 → ℂ) (c0 : Fin 2), (∀ a, (X *ᵥ col) a = X a c0) ∧
        (sem (endS p 3) 1).K k = κ • Matrix.vecMulVec col
          (rowAxis (rdSide (endS p 3) k) (axis (endS p 3))) := by
      by_cases hc' : k.val = 0 ∨ k.val = 1 ∨ k.val = 4 ∨ k.val = 5
      · exact ⟨![1, 0], 0, fun a => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
          by rw [hκ, if_pos hc']⟩
      · exact ⟨![0, 1], 1, fun a => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
          by rw [hκ, if_neg hc']⟩
    refine ⟨fun i hi => ?_, ?_, X *ᵥ col,
      κ • (rowAxis (rdSide (endS p 3) k) (axis (endS p 3)) ᵥ* kw), ?_, ?_, ?_⟩
    · show y.2.1 i = s i
      rw [hO i hi, Function.update_of_ne hi]
      exact hOther p i hi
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
    · show y.2.2 * onWay4 3 ((sem (endS p 3) 1).K k) * APFTarget.kron (1 : M4) (K p) = _
      rw [hX, hkw, ← APFSib.DeliverThm.onWay4_helper 3 (Or.inr rfl) kw, APFSib.LabelTreeThm.onWay4_mul,
        APFSib.LabelTreeThm.onWay4_mul, hκ', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
        Matrix.vecMulVec_mul, ← Matrix.vecMulVec_smul]
  · intro ψ
    have hη' : η ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2) * wt ψ ≤ mass (fun t : Bool => t) ψ
        (Finset.univ.val.map fun p => (tag p, endS p, APFTarget.kron (1 : M4) (K p))) := by
      rw [mass_univ]
      exact weight_of_pform tag K _ hWt ψ
    exact bring_mass_ge sem _ _ _ _ _ _ c hc.le
      (fun e => (e 3).2 = ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2) ∧ e u = s u)
      (fun x hx hx1 => by
        obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hx
        exact ⟨hHome p hx1, hOther p u hu⟩)
      (fun e he ψ' => flat_mass_ge sem _ _ _ _ e c (fun k ψ'' =>
        le_trans (mul_le_mul_of_nonneg_right (hcle' (e 3) he.1 k) (wt_nonneg ψ''))
          (hg ((sem (e 3) 1).next k) (Function.update e 3 ((sem (e 3) 1).next k)) (Function.update_self _ _ _)
            ((Function.update_of_ne hu _ _).trans he.2) (hpar2 (e 3) he.1 k) ψ'')) ψ')
      ψ hη'

end APFSib.OneWorldBringThm

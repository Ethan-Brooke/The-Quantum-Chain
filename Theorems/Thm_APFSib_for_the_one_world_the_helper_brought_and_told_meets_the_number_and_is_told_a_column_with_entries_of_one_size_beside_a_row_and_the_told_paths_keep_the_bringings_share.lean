/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_the_helper_brought_and_told_meets_the_number_and_is_told_a_column_with_entries_of_one_size_beside_a_row_and_the_told_paths_keep_the_bringings_share
title: For the one world, the helper brought and told meets the number and is told a column with entries of one
 size beside a row; and the told paths keep the bringing's share
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:01 Pacific: "proceed", to this seat's line on the builder's row 236 and the
 bringing that tells the helper's map. This pass's row on the helper brought and told. Row 228
 (after_the_reading_a_good_path_ends_at_the_number_with_a_flat_map, after_the_reading_the_good_paths_keep_a_share,
 pos_lower), whose main proof this row's follows step for step. The builder's walk home on its helper (row 222),
 his reach and his the_x_reading_leaves_a_corner_read_on_a_unit_axis.
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, with the
 one world's rule of meeting.
statement: in words. u is a number other than helper 3.
 1. (a_told_path_of_the_helper_brought_meets_the_number_and_is_told_a_column_beside_a_row) Take the walk's paths
    as given: each leaves every number but helper 3 where it was, is a map on helper 3, and where good ends at
    u's context one place ahead of u. Then every path of the bringing that is told a map Xt leaves every number
    but helper 3 where it was, ends where helper 3 meets u, and Xt is a column f beside a row e, with the two
    entries of f of one size and not nought; and the path's whole map is Xt after a map on helper 3.
 2. (for_the_one_world_the_helper_brought_and_told_meets_the_number_and_is_told_a_column_beside_a_row) There are
    a walk and runs, and for each situation of u a number c above nought, so that from every s with u at that
    situation the bringing that tells has paths where every told path is as in 1, and the told paths keep at
    least c of every vector.
note: It is row 228 with a good end told its map. What it does not say: the turns a round then leaves, as
 functions of what is told; that is the next row. c is set by u's situation, as in row 228. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_helper_brought_and_told_has_the_bringings_paths_with_fuller_tags_and_a_good_path_is_told_the_map_it_has_done_on_the_helper_since_before_the_reading
import Theorems.Thm_APFSib_for_the_one_world_the_helper_is_brought_to_a_number_holding_a_column_with_entries_of_one_size_and_its_good_paths_keep_a_share_above_nought_set_by_that_numbers_situation

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Reach APFOne.Parity APFSib.ResRetry APFPaper6.TurnRule3 APFSib.BridgeThm APFSib.FlatHelper
  APFSib.FlatHelperThm APFSib.OneWorldTryThm APFSib.OneWorldBringThm APFSib.TellBring APFSib.TellBringThm

namespace APFSib.OneWorldTellBringThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- **A told path of the helper brought meets the number, and is told a column beside a row.** -/
theorem a_told_path_of_the_helper_brought_meets_the_number_and_is_told_a_column_beside_a_row
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u : Fin 4) (hu : u ≠ 3) (jsq : Sit × Sit → List (Fin 32))
    (hjsq : ∀ a : Sit × Sit, par a.2.2.2 = par a.1.2.2 →
      (qRun a.1 (jsq a)).2.2 = a.2.2.2 ∧ (qRun a.1 (jsq a)).2.1 = a.2.2.1 ∧ Monomial (qMap a.1 (jsq a)))
    (s : Fin 4 → Sit) (mW : Multiset (Bool × (Fin 4 → Sit) × Matrix W4 W4 ℂ))
    (hW : ∀ w ∈ mW, (∀ i, i ≠ 3 → w.2.1 i = s i) ∧ (∃ kw : M2', w.2.2 = onWay4 3 kw) ∧
      (w.1 = true → (w.2.1 3).2 = ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2))) :
    ∀ x ∈ bringTM sem (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16))
        (fun s' => (jsq (s' 3, s' u)).map Fin.val) mW, ∀ Xt : M2', x.1 = some Xt →
      (∀ i, i ≠ 3 → x.2.1 i = s i) ∧ oneWorldMeets (x.2.1 u) (x.2.1 3) = true ∧
      ∃ (f e : Fin 2 → ℂ) (kw : M2'), ‖f 1‖ = ‖f 0‖ ∧ f 0 ≠ 0 ∧ Xt = Matrix.vecMulVec f e ∧
        x.2.2 = onWay4 3 (Xt * kw) := by
  obtain ⟨rdSide, axis, hrd, -⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  intro x hx Xt ht
  obtain ⟨w, hw, htp, y', hy', rfl⟩ := mem_bringTM sem _ _ _ _ mW x hx Xt ht
  obtain ⟨hOth, ⟨kw, hkw⟩, hHome⟩ := hW w hw
  obtain ⟨k, y, hy, rfl⟩ := mem_flatTM sem _ _ _ _ w.2.1 y' hy'
  have hty : y.1 = some Xt := ht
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
  have hyf : retag Option.isSome y ∈ flat2M sem (fun _ => (2 : Fin 4)) (fun _ j => decide (j.val < 16))
      (fun s' => (jsq (s' 3, s' u)).map Fin.val) (Function.update w.2.1 3 ((sem (w.2.1 3) 1).next k)) := by
    rw [← flat2T_forget sem (fun _ => (2 : Fin 4)) (fun _ j => decide (j.val < 16))
      (fun s' => (jsq (s' 3, s' u)).map Fin.val) ((sem (w.2.1 3) 1).K k)]
    exact Multiset.mem_map_of_mem _ hy
  have htf : (retag Option.isSome y).1 = true := by
    show y.1.isSome = true
    rw [hty]
    rfl
  obtain ⟨hO, hE, X, hX, f1, f2⟩ := after_the_reading_a_good_path_ends_at_the_number_with_a_flat_map sem h2 u hu
    jsq hjsq (Function.update w.2.1 3 ((sem (w.2.1 3) 1).next k))
    (by rw [e3, eu]; exact hpar2) (retag Option.isSome y) hyf htf
  have hO' : ∀ i, i ≠ 3 → y.2.1 i = Function.update w.2.1 3 ((sem (w.2.1 3) 1).next k) i := hO
  have hE' : (y.2.1 3).2 = (Function.update w.2.1 3 ((sem (w.2.1 3) 1).next k) u).2 := hE
  have hX' : y.2.2 = onWay4 3 X := hX
  rw [eu] at hE'
  have hyu : y.2.1 u = s u := (hO' u hu).trans eu
  obtain ⟨Z, hZ, hT⟩ := flat2T_told sem (fun _ => (2 : Fin 4)) (fun _ j => decide (j.val < 16))
    (fun s' => (jsq (s' 3, s' u)).map Fin.val) ((sem (w.2.1 3) 1).K k) _ y hy
  have hZX : Z = X := onWay4_three_inj Z X (hZ.symm.trans hX')
  have hXt : Xt = X * (sem (w.2.1 3) 1).K k := by rw [hT Xt hty, hZX]
  obtain ⟨κ, hκ⟩ := hrd (w.2.1 3) k
  obtain ⟨col, c0, hcol, hκ'⟩ : ∃ (col : Fin 2 → ℂ) (c0 : Fin 2), (∀ a, (X *ᵥ col) a = X a c0) ∧
      (sem (w.2.1 3) 1).K k = κ • Matrix.vecMulVec col
        (rowAxis (rdSide (w.2.1 3) k) (axis (w.2.1 3))) := by
    by_cases hc' : k.val = 0 ∨ k.val = 1 ∨ k.val = 4 ∨ k.val = 5
    · exact ⟨![1, 0], 0, fun a => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
        by rw [hκ, if_pos hc']⟩
    · exact ⟨![0, 1], 1, fun a => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
        by rw [hκ, if_neg hc']⟩
  refine ⟨fun i hi => ?_, ?_, X *ᵥ col, κ • rowAxis (rdSide (w.2.1 3) k) (axis (w.2.1 3)), kw, ?_, ?_, ?_, ?_⟩
  · show y.2.1 i = s i
    rw [hO' i hi, Function.update_of_ne hi]
    exact hOth i hi
  · show oneWorldMeets (y.2.1 u) (y.2.1 3) = true
    simp only [oneWorldMeets, decide_eq_true_eq]
    rw [hyu, hE']
    exact ⟨rfl, rfl⟩
  · rw [hcol 1, hcol 0, f1 1 c0, f1 0 c0]
  · rw [hcol 0]
    intro h0
    have := f1 0 c0
    rw [h0, norm_zero] at this
    exact f2 (norm_eq_zero.mp this.symm)
  · rw [hXt, hκ', Matrix.mul_smul, Matrix.mul_vecMulVec, ← Matrix.vecMulVec_smul]
  · show y.2.2 * onWay4 3 ((sem (w.2.1 3) 1).K k) * w.2.2 = onWay4 3 (Xt * kw)
    rw [hX', hkw, APFSib.LabelTreeThm.onWay4_mul, APFSib.LabelTreeThm.onWay4_mul, hXt]

/-- **For the one world, the helper brought and told meets the number and is told a column beside a row,** and
the told paths keep the bringing's share. -/
theorem for_the_one_world_the_helper_brought_and_told_meets_the_number_and_is_told_a_column_beside_a_row
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u : Fin 4) (hu : u ≠ 3) :
    ∃ (W : (Fin 4 → Sit) → HProg sem oneWorldMeets Bool) (js1 : (Fin 4 → Sit) → List ℕ),
      ∀ x0 : Sit, ∃ c : ℝ, 0 < c ∧ ∀ s : Fin 4 → Sit, s u = x0 →
        ∃ m : Multiset (Option M2' × (Fin 4 → Sit) × Matrix W4 W4 ℂ),
          HasPaths (bringT sem oneWorldMeets W (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
            (fun _ j => decide (j.val < 16)) js1) s m ∧
          (∀ x ∈ m, ∀ Xt : M2', x.1 = some Xt → (∀ i, i ≠ 3 → x.2.1 i = s i) ∧
            oneWorldMeets (x.2.1 u) (x.2.1 3) = true ∧
            ∃ (f e : Fin 2 → ℂ) (kw : M2'), ‖f 1‖ = ‖f 0‖ ∧ f 0 ≠ 0 ∧ Xt = Matrix.vecMulVec f e ∧
              x.2.2 = onWay4 3 (Xt * kw)) ∧
          ∀ ψ : W4 → ℂ, c * wt ψ ≤ mass (fun t : Option M2' => t.isSome) ψ m := by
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
  refine ⟨bringTM sem (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16))
      (fun s' => (jsq (s' 3, s' u)).map Fin.val)
      (Finset.univ.val.map fun p => (tag p, endS p, APFTarget.kron (1 : M4) (K p))), ?_, ?_, ?_⟩
  · exact bringT_paths sem oneWorldMeets _ _ _ _ _ s _ (paths_of_pform _ s ι tag endS K hF)
  · refine a_told_path_of_the_helper_brought_meets_the_number_and_is_told_a_column_beside_a_row sem h1 h2 u hu
      jsq hjsq s _ (fun w hw => ?_)
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hw
    obtain ⟨kw, hkw⟩ := hK p
    refine ⟨fun i hi => hOther p i hi, ⟨kw, ?_⟩, fun htp => hHome p htp⟩
    show APFTarget.kron (1 : M4) (K p) = onWay4 3 kw
    rw [hkw, ← APFSib.DeliverThm.onWay4_helper 3 (Or.inr rfl) kw]
  · intro ψ
    rw [bringT_mass]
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

end APFSib.OneWorldTellBringThm

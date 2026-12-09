/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_every_path_of_the_round_that_tells_once_or_repeated_is_a_diagonal_on_the_two_numbers_sides_beside_a_map_on_the_helper_with_the_turns_and_shares_as_before
title: For the one world, every path of the round that tells, once or repeated, is a diagonal on the two numbers'
 sides beside a map on the helper; with the turns and shares as before
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 11:34 Pacific: "proceed", to this seat's line on item 5, nearness to CZ of the
 register with a carrier. This pass's row on the form of a path through one helper. Rows 243 and 245, whose
 statements and proofs these two theorems carry whole, each with one clause added; rows 237 and 244.
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, with the
 one world's rule of meeting.
statement: in words. u and v are two numbers other than helper 3.
 1. (for_the_one_world_every_path_of_a_round_that_tells_is_a_diagonal_beside_the_helper) All that row 243 says
    of the rounds R n that tell, and also: every path of the round, of whatever kind, is a diagonal map whose
    entry at a corner is set by the sides of u and v there, after a map on helper 3.
 2. (for_the_one_world_every_path_of_the_round_that_tells_repeated_is_a_diagonal_beside_the_helper) All that row
    245 says of those rounds repeated, and also the same of every path of the repeated round.
note: Rows 243 and 245 stand. These two say the same of rounds that are named again here, because a round is
 given there only as "there are rounds", and the sum of the losses needs the new clause of the same rounds. The
 diagonal need not be of size one and may be nought. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_the_round_that_tells_repeated_does_CZ_after_turns_of_the_two_numbers_that_are_the_products_of_the_turns_read_from_what_its_rounds_are_told
import Theorems.Thm_APFSib_every_path_of_a_repeated_program_has_a_form_kept_under_products_and_a_path_through_one_helper_told_its_column_is_a_diagonal_on_the_two_numbers_sides_beside_a_map_on_the_helper

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Reach APFOne.Parity APFSib.ResRetry APFPaper6.TurnRule3 APFSib.BridgeThm APFSib.FlatHelper
  APFSib.FlatHelperThm APFSib.OneWorldTryThm APFSib.OneWorldBringThm APFSib.Telling APFSib.UndoWeightThm
  APFSib.OneWorldUndoThm APFSib.Round APFSib.RoundThm APFSib.OneWorldRoundThm APFSib.TellBring
  APFSib.TellBringThm APFSib.OneWorldTellBringThm APFSib.TellRound APFSib.TellRoundThm
  APFSib.OneWorldTellRoundThm APFSib.Repeat APFSib.RepeatThm APFSib.TellRepeat APFSib.TellRepeatThm
  APFSib.OneWorldTellRepeatThm APFSib.DiagPathThm

namespace APFSib.OneWorldDiagPathThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- **For the one world, every path of a round that tells is a diagonal beside a map on the helper,** with all
that row 243 says of it. -/
theorem for_the_one_world_every_path_of_a_round_that_tells_is_a_diagonal_beside_the_helper
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) :
    ∃ R : ℕ → HProg sem oneWorldMeets (Option M2' × TryTag), ∀ x0 y0 : Sit, par y0.2.2 = par x0.2.2 →
      ∃ p : ℝ, 0 < p ∧ ∀ (n : ℕ) (s : Fin 4 → Sit), s u = x0 → s v = y0 →
        ∃ m : Multiset ((Option M2' × TryTag) × (Fin 4 → Sit) × Matrix W4 W4 ℂ), HasPaths (R n) s m ∧
          (∀ x ∈ m, ∀ i, i ≠ 3 → x.2.1 i = s i) ∧
          (∀ x ∈ m, isGate x.1.2 = true → (∀ a, ‖tagTurnU x.1 a‖ = 1) ∧ (∀ a, ‖tagTurnV x.1 a‖ = 1) ∧
            ∃ (c : ℂ) (X : M2'), x.2.2 = c • (onWay4 u (Matrix.diagonal (tagTurnU x.1)) *
              onWay4 v (Matrix.diagonal (tagTurnV x.1)) * czOn u v * onWay4 3 X)) ∧
          (∀ x ∈ m, isUndo x.1.2 = true → isTelling x.1.2 = false → (∀ a, ‖tagTurnU x.1 a‖ = 1) ∧
            ∃ (c : ℂ) (X : M2'), x.2.2 = c • (onWay4 u (Matrix.diagonal (tagTurnU x.1)) * onWay4 3 X)) ∧
          (∀ x ∈ m, x.1.2 = TryTag.none → ∃ X : M2', x.2.2 = onWay4 3 X) ∧
          (∀ ψ : W4 → ℂ, p * wt ψ ≤ mass (fun t : Option M2' × TryTag => isGate t.2) ψ m) ∧
          (∀ ψ : W4 → ℂ, mass (fun t : Option M2' × TryTag => isTelling t.2) ψ m ≤ (1 / 3 : ℝ) ^ n * wt ψ) ∧
          (∀ ψ : W4 → ℂ, mass (fun _ : Option M2' × TryTag => true) ψ m = wt ψ) ∧
          (∀ x ∈ m, ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
            x.2.2 = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X) := by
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
  obtain ⟨jsOf, G, hGpos, hTry⟩ := a_try_with_its_paths_with_both_meetings_named sem h1 h2 u v hv
  obtain ⟨rdSide, axis, hrd, -⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  refine ⟨fun n => roundT
      (bringT sem oneWorldMeets (fun s => Wc ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2))
        (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16))
        (fun s' => (jsq (s' 3, s' u)).map Fin.val))
      (tryP sem oneWorldMeets u v hu hv (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
        (fun s' => jsOf (s' 3) (s' v)) n) TryTag.none, fun x0 y0 hpar => ?_⟩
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
  -- the bringing that tells
  obtain ⟨mBT, hmBT⟩ : ∃ mBT : Multiset (Option M2' × (Fin 4 → Sit) × Matrix W4 W4 ℂ),
      mBT = bringTM sem (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16))
        (fun s' => (jsq (s' 3, s' u)).map Fin.val) mW := ⟨_, rfl⟩
  have hBTpaths : HasPaths (bringT sem oneWorldMeets
      (fun s => Wc ((s u).2.1, APFPaper6.MarkGrid.ahead 0 (s u).2.2)) (fun _ => (2 : Fin 4))
      (fun _ => (1 : Fin 4)) (fun _ j => decide (j.val < 16)) (fun s' => (jsq (s' 3, s' u)).map Fin.val)) s
      mBT := by
    rw [hmBT]
    exact bringT_paths sem oneWorldMeets _ _ _ _ _ s _ hWpaths
  have hfor : mBT.map (retag Option.isSome) = mB := by
    rw [hmBT, hmB]
    exact bringT_forget sem _ _ _ _ mW
  have hBTgood : ∀ x ∈ mBT, ∀ Xt : M2', x.1 = some Xt → (∀ i, i ≠ 3 → x.2.1 i = s i) ∧
      oneWorldMeets (x.2.1 u) (x.2.1 3) = true ∧
      ∃ (f e : Fin 2 → ℂ) (kw : M2'), ‖f 1‖ = ‖f 0‖ ∧ f 0 ≠ 0 ∧ Xt = Matrix.vecMulVec f e ∧
        x.2.2 = onWay4 3 (Xt * kw) := by
    rw [hmBT]
    exact a_told_path_of_the_helper_brought_meets_the_number_and_is_told_a_column_beside_a_row sem h1 h2 u hu
      jsq hjsq s mW hWfacts
  have hBTall : ∀ x ∈ mBT, (∀ i, i ≠ 3 → x.2.1 i = s i) ∧ ∃ X : M2', x.2.2 = onWay4 3 X := fun x hx =>
    hBall (retag Option.isSome x) (by rw [← hfor]; exact Multiset.mem_map_of_mem _ hx)
  have hRTpaths := roundT_paths _ _ TryTag.none s mBT hBTpaths
    (fun e => APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
      (fun s' => jsOf (s' 3) (s' v)) n e)
    (fun e => the_trys_paths sem oneWorldMeets u v hu hv _ _ _ n e)
  have hRfor : (roundTM mBT
      (fun e => APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
        (fun s' => jsOf (s' 3) (s' v)) n e) TryTag.none).map (retag Prod.snd) =
      roundM mB (fun e => APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4))
        (fun _ => (1 : Fin 4)) (fun s' => jsOf (s' 3) (s' v)) n e) := by
    rw [roundT_forget, hfor]
  have eG : ∀ ψ : W4 → ℂ, mass (fun t : Option M2' × TryTag => isGate t.2) ψ (roundTM mBT
      (fun e => APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
        (fun s' => jsOf (s' 3) (s' v)) n e) TryTag.none) =
      mass isGate ψ (roundM mB (fun e => APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4))
        (fun _ => (1 : Fin 4)) (fun s' => jsOf (s' 3) (s' v)) n e)) := fun ψ => by
    rw [← hRfor, mass_retag]
  have eT : ∀ ψ : W4 → ℂ, mass (fun t : Option M2' × TryTag => isTelling t.2) ψ (roundTM mBT
      (fun e => APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
        (fun s' => jsOf (s' 3) (s' v)) n e) TryTag.none) =
      mass isTelling ψ (roundM mB (fun e => APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4))
        (fun _ => (1 : Fin 4)) (fun s' => jsOf (s' 3) (s' v)) n e)) := fun ψ => by
    rw [← hRfor, mass_retag]
  refine ⟨_, hRTpaths, ?_, ?_, ?_, ?_, ?_, ?_, fun ψ => paths_total _ s _ hRTpaths ψ, ?_⟩
  · intro x hx i hi
    obtain ⟨w, hw, h | h⟩ := mem_roundTM _ _ _ x hx
    · obtain ⟨Xt, -, y, hy, rfl⟩ := h
      show y.2.1 i = s i
      rw [(every_path_of_the_try_is_told_its_map sem oneWorldMeets u v _ _ _ n w.2.1 y hy).2.1 i hi]
      exact (hBTall w hw).1 i hi
    · obtain ⟨-, rfl⟩ := h
      exact (hBTall w hw).1 i hi
  · intro x hx hgx
    obtain ⟨w, hw, h | h⟩ := mem_roundTM _ _ _ x hx
    · obtain ⟨Xt, hw1, y, hy, rfl⟩ := h
      obtain ⟨hOth, hmeet, f, e0, kw, hf, hf0, hXt, hwm⟩ := hBTgood w hw Xt hw1
      obtain ⟨-, hpe⟩ := hEnd w.2.1 hmeet hOth
      obtain ⟨r1, r2, G', R', κ, yv, ρ, htag, hmap, hR, hρ, hρ0, hm, h0, ho⟩ :=
        (hTry w.2.1 hmeet hpe).2 n y hy hgx
      obtain ⟨hU, hV, c', X', hEq⟩ :=
        a_path_with_both_meetings_told_its_column_is_CZ_after_the_turns_read_from_what_it_is_told u v hu hv
          r1 r2 G' R' Xt κ yv ρ f e0 kw hR hXt hf hf0 hρ hρ0 hm h0 ho
      show (∀ a, ‖tagTurnU (some Xt, y.1) a‖ = 1) ∧ (∀ a, ‖tagTurnV (some Xt, y.1) a‖ = 1) ∧
        ∃ (c : ℂ) (X : M2'), y.2.2 * w.2.2 = c • (onWay4 u (Matrix.diagonal (tagTurnU (some Xt, y.1))) *
          onWay4 v (Matrix.diagonal (tagTurnV (some Xt, y.1))) * czOn u v * onWay4 3 X)
      rw [hwm, hmap, htag]
      exact ⟨hU, hV, c', X', hEq⟩
    · obtain ⟨-, rfl⟩ := h
      simp [isGate] at hgx
  · intro x hx hux htx
    obtain ⟨w, hw, h | h⟩ := mem_roundTM _ _ _ x hx
    · obtain ⟨Xt, hw1, y, hy, rfl⟩ := h
      obtain ⟨-, -, f, e0, kw, hf, -, hXt, hwm⟩ := hBTgood w hw Xt hw1
      obtain ⟨hK, -, hTag, -⟩ := every_path_of_the_try_is_told_its_map sem oneWorldMeets u v _ _ _ n w.2.1 y hy
      obtain ⟨t, e', K⟩ := y
      have hK' : K = pathMap u v t := hK
      have hux' : isUndo t = true := hux
      have htx' : isTelling t = false := htx
      cases t with
      | none => simp [isUndo] at hux'
      | gate r1 r2 G' R' => simp [isUndo] at hux'
      | undo r1 G' R' =>
        obtain ⟨x', k, hR⟩ := hTag
        obtain ⟨κ, hκ⟩ := hrd x' k
        obtain ⟨hU, c', X', hEq⟩ :=
          a_path_with_one_meeting_told_its_column_is_a_turn_read_from_what_it_is_told u v hu r1 G' R' Xt κ _ _
            f e0 kw (hR.trans hκ) hXt hf htx'
        refine ⟨hU, c', X', ?_⟩
        show K * w.2.2 = _
        rw [hwm, hK']
        exact hEq
    · obtain ⟨-, rfl⟩ := h
      simp [isUndo] at hux
  · intro x hx hnx
    obtain ⟨w, hw, h | h⟩ := mem_roundTM _ _ _ x hx
    · obtain ⟨Xt, hw1, y, hy, rfl⟩ := h
      obtain ⟨-, hmeet, -⟩ := hBTgood w hw Xt hw1
      exact absurd hnx
        ((every_path_of_the_try_is_told_its_map sem oneWorldMeets u v _ _ _ n w.2.1 y hy).2.2.2 hmeet)
    · obtain ⟨-, rfl⟩ := h
      exact (hBTall w hw).2
  · intro ψ
    rw [eG ψ]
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
    rw [eT ψ]
    exact round_share_le isTelling rfl mB _ ((1 / 3 : ℝ) ^ n) (by positivity)
      (fun e ψ' => for_the_one_world_the_trys_paths_whose_reading_tells_weigh_at_most_a_third_to_the_depth_of_undo
        sem h1 h2 oneWorldMeets u v _ n e ψ') ψ (paths_total _ s mB hBpaths ψ)
  · intro x hx
    obtain ⟨w, hw, h | h⟩ := mem_roundTM _ _ _ x hx
    · obtain ⟨Xt, hw1, y, hy, rfl⟩ := h
      obtain ⟨-, -, f, e0, kw, -, -, hXt, hwm⟩ := hBTgood w hw Xt hw1
      obtain ⟨hK, -, hTag, -⟩ := every_path_of_the_try_is_told_its_map sem oneWorldMeets u v _ _ _ n w.2.1 y hy
      obtain ⟨t, e', K⟩ := y
      have hK' : K = pathMap u v t := hK
      show ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
        K * w.2.2 = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X
      rw [hwm, hK', hXt]
      cases t with
      | none =>
        obtain ⟨d, X, hX⟩ := diag_form_helper u v (Matrix.vecMulVec f e0 * kw)
        exact ⟨d, X, by
          show (1 : Matrix W4 W4 ℂ) * onWay4 3 (Matrix.vecMulVec f e0 * kw) = _
          rw [Matrix.one_mul, hX]⟩
      | gate r1 r2 G' R' =>
        obtain ⟨-, x', k, -, hR⟩ := hTag
        obtain ⟨κ, hκ⟩ := hrd x' k
        exact a_path_with_both_meetings_told_its_column_is_a_diagonal_beside_the_helper u v hu hv r1 r2 G' R'
          κ _ _ f e0 kw (hR.trans hκ)
      | undo r1 G' R' =>
        obtain ⟨x', k, hR⟩ := hTag
        obtain ⟨κ, hκ⟩ := hrd x' k
        exact a_path_with_one_meeting_told_its_column_is_a_diagonal_beside_the_helper u v hu r1 G' R' κ _ _
          f e0 kw (hR.trans hκ)
    · obtain ⟨-, rfl⟩ := h
      obtain ⟨-, X, hX⟩ := hBTall w hw
      obtain ⟨d, X', hX'⟩ := diag_form_helper u v X
      exact ⟨d, X', by
        show w.2.2 = _
        rw [hX, hX']⟩

/-- **For the one world, every path of the round that tells, repeated, is a diagonal beside a map on the
helper,** with all that row 245 says of it. -/
theorem for_the_one_world_every_path_of_the_round_that_tells_repeated_is_a_diagonal_beside_the_helper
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
          (∀ ψ : W4 → ℂ, mass (fun _ : List (Option M2' × TryTag) => true) ψ m = wt ψ) ∧
          (∀ x ∈ m, ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
            x.2.2 = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X) := by
  obtain ⟨R, hR⟩ := for_the_one_world_every_path_of_a_round_that_tells_is_a_diagonal_beside_the_helper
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
    fun e he => (hmR e (hI e he).1 (hI e he).2).2.2.2.2.2.2.2.1
  refine ⟨repM (fun t : Option M2' × TryTag => isGate t.2) mR N s, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact rep_maps_all (fun t : Option M2' × TryTag => isGate t.2) mR (fun e => ∀ i, i ≠ 3 → e i = s i) hkeep
      (fun M => ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
        M = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X)
      (diag_form_one u v) (fun e he x hx => (hmR e (hI e he).1 (hI e he).2).2.2.2.2.2.2.2.2 x hx)
      (fun a b ha hb => diag_form_mul u v hu hv a b ha hb) N s hs

end APFSib.OneWorldDiagPathThm

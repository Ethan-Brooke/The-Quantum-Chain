/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_a_round_that_tells_does_CZ_after_turns_of_the_two_numbers_read_from_what_its_end_is_told_or_a_turn_so_read_or_nothing_or_tells_with_the_rounds_shares
title: For the one world, a round that tells does CZ after turns of the two numbers read from what its end is
 told; or a turn so read, or nothing, or tells; with the round's shares
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:18 Pacific: "proceed", to this seat's line on the builder's row 239 and a round
 on the bringing that tells, with the turns it leaves as functions of what is told. This pass's row on the round
 that tells; rows 240 and 241 (the bringing that tells); row 235, whose two proofs this row's follow step for
 step; rows 223, 231 and 234.
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, with the
 one world's rule of meeting.
statement: in words. u and v are two numbers other than helper 3.
 1. (a_try_with_its_paths_with_both_meetings_named) Row 235's try, with each path with both meetings named: its
    tag, its map as the tag's, the reading's branch map a multiple of a column beside a row with entries of one
    size, and the held map with entries of one size and columns at right angles.
 2. (for_the_one_world_a_round_that_tells_does_CZ_after_the_turns_read_from_what_it_is_told) There are rounds R n,
    each the bringing that tells then the try, and for any two situations whose places share a parity a number p
    above nought, so that from every s with u and v at those situations the round R n has paths where
    (a) every path leaves every number but helper 3 where it was;
    (b) on a path with both meetings, tagTurnU and tagTurnV of what the end is told are of size one, and the
        path is a multiple of those turns of u and v, CZ on u and v, and a map on helper 3;
    (c) on a path with one meeting whose reading does not tell, tagTurnU of what the end is told is of size one,
        and the path is a multiple of that turn of u and a map on helper 3;
    (d) a path whose try is told nothing is a map on helper 3;
    (e) the paths with both meetings keep at least p of every vector, the paths whose reading tells at most
        (1/3)^n, and the paths together the whole.
note: It is row 235 with the turns named as functions of what the end is told. What it does not say: the round
 repeated with the turns of all its rounds named, the undoing, or nearness to CZ. p is set by the two situations.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_a_round_does_CZ_up_to_turns_with_a_share_set_by_the_two_numbers_situations_or_leaves_a_turn_of_the_first_or_nothing_or_tells_with_at_most_a_third_to_the_depth
import Theorems.Thm_APFSib_for_the_one_world_the_helper_brought_and_told_meets_the_number_and_is_told_a_column_with_entries_of_one_size_beside_a_row_and_the_told_paths_keep_the_bringings_share
import Theorems.Thm_APFSib_the_round_that_tells_has_the_rounds_paths_with_fuller_tags_and_a_path_told_its_column_is_CZ_or_a_turn_after_the_turns_read_from_what_it_is_told

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Reach APFOne.Parity APFSib.ResRetry APFPaper6.TurnRule3 APFSib.BridgeThm APFSib.FlatHelper
  APFSib.FlatHelperThm APFSib.OneWorldTryThm APFSib.OneWorldBringThm APFSib.Telling APFSib.UndoWeightThm
  APFSib.OneWorldUndoThm APFSib.Round APFSib.RoundThm APFSib.OneWorldRoundThm APFSib.TellBring
  APFSib.TellBringThm APFSib.OneWorldTellBringThm APFSib.TellRound APFSib.TellRoundThm

namespace APFSib.OneWorldTellRoundThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Row 235's try, with each path with both meetings named. -/
theorem a_try_with_its_paths_with_both_meetings_named (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u v : Fin 4) (hv : v ≠ 3) :
    ∃ (jsOf : Sit → Sit → List ℕ) (G : Sit → Sit → ℝ),
      (∀ x y : Sit, par y.2.2 = par x.2.2 → 0 < G x y) ∧
      ∀ s : Fin 4 → Sit, oneWorldMeets (s u) (s 3) = true → par (s v).2.2 = par (s 3).2.2 →
        (∀ (n : ℕ) (ψ : W4 → ℂ), mass isGate ψ
          (APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4))
            (fun s' => jsOf (s' 3) (s' v)) n s) = G (s 3) (s v) * wt ψ) ∧
        ∀ (n : ℕ), ∀ x ∈ APFSib.TryPaths.tryM sem oneWorldMeets u v (fun _ => (2 : Fin 4))
            (fun _ => (1 : Fin 4)) (fun s' => jsOf (s' 3) (s' v)) n s, isGate x.1 = true →
          ∃ (r1 r2 : Bool) (G' R : M2') (κ : ℂ) (y ρ : Fin 2 → ℂ), x.1 = TryTag.gate r1 r2 G' R ∧
            x.2.2 = pathMap u v x.1 ∧ R = κ • Matrix.vecMulVec y ρ ∧ ‖ρ 1‖ = ‖ρ 0‖ ∧ ρ 0 ≠ 0 ∧
            (∀ i j, ‖G' i j‖ = ‖G' 0 0‖) ∧ G' 0 0 ≠ 0 ∧
            star (G' 0 0) * G' 0 1 + star (G' 1 0) * G' 1 1 = 0 := by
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
  refine ⟨fun n ψ => ?_, fun n x hx hg => ?_⟩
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
      exact ⟨r1, r2, _, R, κ, _, _, rfl, hK', hR.trans hκ, hρ, hρ0, hm, h0, ho⟩

/-- **For the one world, a round that tells does CZ after the turns read from what its end is told;** or it
leaves a turn so read, or nothing, or tells; with the round's shares. -/
theorem for_the_one_world_a_round_that_tells_does_CZ_after_the_turns_read_from_what_it_is_told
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
          (∀ ψ : W4 → ℂ, mass (fun _ : Option M2' × TryTag => true) ψ m = wt ψ) := by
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
  refine ⟨_, hRTpaths, ?_, ?_, ?_, ?_, ?_, ?_, fun ψ => paths_total _ s _ hRTpaths ψ⟩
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

end APFSib.OneWorldTellRoundThm

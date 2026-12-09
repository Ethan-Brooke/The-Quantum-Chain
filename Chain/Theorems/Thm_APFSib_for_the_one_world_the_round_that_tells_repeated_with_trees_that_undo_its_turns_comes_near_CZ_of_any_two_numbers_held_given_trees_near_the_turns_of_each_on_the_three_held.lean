/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_the_round_that_tells_repeated_with_trees_that_undo_its_turns_comes_near_CZ_of_any_two_numbers_held_given_trees_near_the_turns_of_each_on_the_three_held
title: For the one world, the round that tells, repeated, with trees that undo its turns, comes near CZ of any
 two numbers held, given trees near the turns of each on the three held
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 12:52 Pacific: "proceed", to this seat's line on piece a of the plan for item 7:
 CZ of the two carriers on the three held, by row 254's proof. Row 254
 (the_repeated_round_with_its_turns_undone_is_near_CZ, whose proof this carries line for line with the register
 replaced by a second number held; kronS_smul_right, wt_kronS_mulVec, wt_kronvec, diag_unit), rows 251 and 253,
 and the builder's row 232.
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, with the
 one world's rule of meeting. Conditional on trees near every turn of each of the two numbers.
statement: in words. u and v are two numbers held, neither helper 3. Each is given with how a map on it sits on
 the three held, and gz is CZ of u with v as it sits there. Inv says nothing of helper 3 and has u and v at
 places of one parity. From every situation where Inv holds there are trees near every turn of u and of v, in
 row 232's form. Then for every δ above nought, from every situation where Inv holds, there is a tree with
 leaves on the three held beside helper 3, ending where Inv holds, δ-near gz.
note: Row 254's first theorem is the case where v is the register. That row stands; this one does not replace it.
 Nothing here says there are trees near the turns. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_the_round_that_tells_repeated_with_trees_that_undo_its_turns_set_after_its_paths_comes_near_CZ_of_the_register_with_each_carrier_on_the_three_held

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Parity APFPaper6.TurnRule3 APFSib.ResRetry APFSib.BridgeThm APFSib.Telling APFSib.Repeat APFSib.TellRound APFSib.TellRepeat
  APFOne.Chain APFOne.Split APFOne.SplitThm APFOne.Steer APFSib.AfterProgThm APFSib.LossSumThm
  APFSib.OneWorldDiagPathThm APFSib.NearCZThm

namespace APFSib.NearCZTwoThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

/-- **The repeated round with its turns undone is near CZ of two numbers held.** -/
theorem the_repeated_round_with_its_turns_undone_is_near_CZ_of_two_numbers_held (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u : Fin 4) (hu : u ≠ 3) (su : W8 → Fin 2) (hsu : ∀ w : W4, side4 u w = su (split3 w).1)
    (Cu : M2' → Matrix W8 W8 ℂ) (hCu : ∀ Km : M2', onWay4 u Km = kronS split3 (Cu Km) 1)
    (hCuU : ∀ V : M2', Vᴴ * V = 1 → (Cu V)ᴴ * Cu V = 1)
    (hCuM : ∀ Am Bm : M2', Cu Am * Cu Bm = Cu (Am * Bm)) (hCu1 : Cu 1 = 1)
    (v : Fin 4) (hv : v ≠ 3) (sv : W8 → Fin 2) (hsv : ∀ w : W4, side4 v w = sv (split3 w).1)
    (Cv : M2' → Matrix W8 W8 ℂ) (hCv : ∀ Km : M2', onWay4 v Km = kronS split3 (Cv Km) 1)
    (hCvU : ∀ V : M2', Vᴴ * V = 1 → (Cv V)ᴴ * Cv V = 1)
    (hCvM : ∀ Am Bm : M2', Cv Am * Cv Bm = Cv (Am * Bm)) (hCv1 : Cv 1 = 1)
    (gz : Matrix W8 W8 ℂ) (hgz : czOn u v = kronS split3 gz 1) (hgzU : gzᴴ * gz = 1)
    (Inv : (Fin 4 → Sit) → Prop) (hPar : ∀ s, Inv s → par (s v).2.2 = par (s u).2.2)
    (hInv3 : ∀ s e : Fin 4 → Sit, Inv s → (∀ j, j ≠ 3 → e j = s j) → Inv e)
    (hTreeU : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (Cu V))
    (hTreeV : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (Cv V))
    (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → Sit) (hs : Inv s) :
    ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
      ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t gz := by
  classical
  obtain ⟨R, hR⟩ := for_the_one_world_every_path_of_the_round_that_tells_repeated_is_a_diagonal_beside_the_helper
    sem h1 h2 u v hu hv
  obtain ⟨p, hp, hp1, hall⟩ := hR (s u) (s v) (hPar s hs)
  -- the number of rounds, then the depth of undo
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 - p) ^ N < δ / 8 := exists_pow_lt_of_lt_one (by positivity) (by linarith)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((1 : ℝ) / 3) ^ n < δ / (8 * ((N : ℝ) + 1)) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  have hNn : (N : ℝ) * (1 / 3 : ℝ) ^ n ≤ δ / 8 := by
    have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n := by positivity
    have hN1 : (0 : ℝ) < 8 * ((N : ℝ) + 1) := by positivity
    have h4 := (lt_div_iff₀ hN1).mp hn
    nlinarith
  obtain ⟨m, hPaths, hEnds, hClean, hShare, hTot, hDiag⟩ := hall n N s rfl rfl
  obtain ⟨ι, inst, tag, endS, K, hW, hm⟩ := hPaths
  have hmem : ∀ q : ι, (tag q, endS q, K q) ∈ m := fun q => by
    rw [← hm]
    exact Multiset.mem_map.mpr ⟨q, Finset.mem_univ_val q, rfl⟩
  obtain ⟨clean, hclean⟩ : ∃ clean : List (Option M2' × TryTag) → Bool,
      clean = fun l => l.any (fun t => isGate t.2) && !l.any (fun t => isTelling t.2) := ⟨_, rfl⟩
  have hcl : ∀ l, clean l = true →
      l.any (fun t => isGate t.2) = true ∧ l.any (fun t => isTelling t.2) = false := fun l h => by
    rw [hclean] at h
    simpa using h
  have hInvE : ∀ q, Inv (endS q) := fun q => hInv3 s (endS q) hs (fun j hj => hEnds _ (hmem q) j hj)
  -- every path is a map on the three held beside a map on helper 3
  have hprod : ∀ q : ι, ∃ (Am : Matrix W8 W8 ℂ) (Bm : M2'), K q = kronS split3 Am Bm ∧
      (clean (tag q) = true → Am = Cu (Matrix.diagonal (listTurnU (tag q))) *
        Cv (Matrix.diagonal (listTurnV (tag q))) * gz) := by
    intro q
    by_cases hq : clean (tag q) = true
    · obtain ⟨hst, hbd⟩ := hcl _ hq
      obtain ⟨-, -, c, X, hX⟩ := hClean _ (hmem q) hst hbd
      have hX' : K q = c • (onWay4 u (Matrix.diagonal (listTurnU (tag q))) *
          onWay4 v (Matrix.diagonal (listTurnV (tag q))) * czOn u v * onWay4 3 X) := hX
      refine ⟨Cu (Matrix.diagonal (listTurnU (tag q))) *
        Cv (Matrix.diagonal (listTurnV (tag q))) * gz, c • X, ?_, fun _ => rfl⟩
      rw [hX', hCu, hCv, hgz, onWay4_three, kronS_mul, kronS_mul, kronS_mul,
        kronS_smul_right]
      simp only [Matrix.one_mul, Matrix.mul_one]
    · obtain ⟨d, X, hX⟩ := hDiag _ (hmem q)
      have hX' : K q = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X := hX
      refine ⟨Matrix.diagonal fun x : W8 => d (su x) (sv x), X, ?_, fun h => absurd h hq⟩
      have e : (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) =
          kronS split3 (Matrix.diagonal fun x : W8 => d (su x) (sv x)) 1 := by
        rw [APFOne.SteerThm.kronS_diag_one]
        congr 1
        funext w
        rw [hsu w, hsv w]
      rw [hX', e, onWay4_three, kronS_mul, Matrix.one_mul, Matrix.mul_one]
  choose fa fb hfab hfaG using hprod
  -- the gates near which there are trees, and their products
  have hc : ∀ (s' : Fin 4 → Sit) b, ∑ j, ((jsem4 sem oneWorldMeets s' b).K j)ᴴ *
      (jsem4 sem oneWorldMeets s' b).K j = 1 := fun s' b => APFSib.ResWorldThm.jsem4_complete sem oneWorldMeets s' b
  have hclo := chain_closureS split3 hc Inv
    {g : Matrix W8 W8 ℂ | (∃ V : M2', Vᴴ * V = 1 ∧ g = Cu V) ∨
      (∃ V : M2', Vᴴ * V = 1 ∧ g = Cv V)}
    (fun g hg => by
      rcases hg with ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩
      · exact ⟨hCuU V hV, hTreeU V hV⟩
      · exact ⟨hCvU V hV, hTreeV V hV⟩)
  obtain ⟨El, hEl⟩ : ∃ El : List (Option M2' × TryTag) → Matrix W8 W8 ℂ,
      El = fun l => Cv (Matrix.diagonal (listTurnV l))ᴴ *
        Cu (Matrix.diagonal (listTurnU l))ᴴ := ⟨_, rfl⟩
  have hδ1 : 0 < δ / 2 := by positivity
  have hex : ∀ (l : List (Option M2' × TryTag)) (e : Fin 4 → Sit),
      (clean l = true ∧ Inv e ∧ (∀ a, ‖listTurnU l a‖ = 1) ∧ (∀ a, ‖listTurnV l a‖ = 1)) →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) e,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 (δ / 2) t (El l) := fun l e hc' => by
    have hmemE : El l ∈ Submonoid.closure {g : Matrix W8 W8 ℂ | (∃ V : M2', Vᴴ * V = 1 ∧ g = Cu V) ∨
        (∃ V : M2', Vᴴ * V = 1 ∧ g = Cv V)} := by
      rw [hEl]
      refine Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inr ⟨_, ?_, rfl⟩))
        (Submonoid.subset_closure (Or.inl ⟨_, ?_, rfl⟩))
      · rw [Matrix.conjTranspose_conjTranspose]
        exact (diag_unit _ hc'.2.2.2).2
      · rw [Matrix.conjTranspose_conjTranspose]
        exact (diag_unit _ hc'.2.2.1).2
    exact (hclo (El l) hmemE).2 (δ / 2) hδ1 e hc'.2.1
  obtain ⟨k, hk⟩ : ∃ k : List (Option M2' × TryTag) → ∀ e : Fin 4 → Sit,
      TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) e,
      ∀ l e, ((clean l = true ∧ Inv e ∧ (∀ a, ‖listTurnU l a‖ = 1) ∧ (∀ a, ‖listTurnV l a‖ = 1)) →
          ProductLeavesS split3 (k l e) ∧ EndsIn Inv (k l e) ∧ NearS split3 (δ / 2) (k l e) (El l)) ∧
        (¬ clean l = true → k l e = TreeM.done e) := by
    refine ⟨fun l e => if hc' : (clean l = true ∧ Inv e ∧ (∀ a, ‖listTurnU l a‖ = 1) ∧
        (∀ a, ‖listTurnV l a‖ = 1)) then Classical.choose (hex l e hc') else TreeM.done e,
      fun l e => ⟨fun hc' => ?_, fun hc' => ?_⟩⟩
    · simp only [dif_pos hc']
      exact Classical.choose_spec (hex l e hc')
    · have hno : ¬ (clean l = true ∧ Inv e ∧ (∀ a, ‖listTurnU l a‖ = 1) ∧ (∀ a, ‖listTurnV l a‖ = 1)) :=
        fun h => hc' h.1
      simp only [dif_neg hno]
  have hgoodCond : ∀ q, clean (tag q) = true → (clean (tag q) = true ∧ Inv (endS q) ∧
      (∀ a, ‖listTurnU (tag q) a‖ = 1) ∧ (∀ a, ‖listTurnV (tag q) a‖ = 1)) := fun q hq => by
    obtain ⟨hst, hbd⟩ := hcl _ hq
    obtain ⟨hU, hV, -⟩ := hClean _ (hmem q) hst hbd
    exact ⟨hq, hInvE q, hU, hV⟩
  -- the weights
  have hwt : ∀ (q : ι) (w : Fin 2 → ℂ) (v : W8 → ℂ),
      wt (K q *ᵥ fun r : W4 => v (split3 r).1 * w (split3 r).2) = wtF (fa q *ᵥ v) * wtF (fb q *ᵥ w) :=
    fun q w v => by rw [hfab q, wt_kronS_mulVec]
  have htot : ∀ (w : Fin 2 → ℂ) (v : W8 → ℂ),
      ∑ q, wtF (fb q *ᵥ w) * wtF (fa q *ᵥ v) = wtF w * wtF v := fun w v => by
    have h := hTot (fun r : W4 => v (split3 r).1 * w (split3 r).2)
    rw [← hm, mass_univ, wt_kronvec] at h
    rw [mul_comm (wtF w), ← h]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [if_pos rfl, hwt, mul_comm]
  have hgood : ∀ (w : Fin 2 → ℂ) (v : W8 → ℂ),
      (1 - ((1 - p) ^ N + N * (1 / 3 : ℝ) ^ n)) * (wtF w * wtF v) ≤
        ∑ q, if clean (tag q) = true then wtF (fb q *ᵥ w) * wtF (fa q *ᵥ v) else 0 := fun w v => by
    have h := hShare (fun r : W4 => v (split3 r).1 * w (split3 r).2)
    rw [← hm, mass_univ, wt_kronvec] at h
    calc (1 - ((1 - p) ^ N + N * (1 / 3 : ℝ) ^ n)) * (wtF w * wtF v)
        = (1 - (1 - p) ^ N - N * (1 / 3 : ℝ) ^ n) * (wtF v * wtF w) := by ring
      _ ≤ _ := h
      _ = ∑ q, if clean (tag q) = true then wtF (fb q *ᵥ w) * wtF (fa q *ᵥ v) else 0 := by
          refine Finset.sum_congr rfl (fun q _ => ?_)
          have hcq : clean (tag q) =
              ((tag q).any (fun t => isGate t.2) && !(tag q).any (fun t => isTelling t.2)) := by rw [hclean]
          rw [hcq]
          by_cases hq : ((tag q).any (fun t => isGate t.2) && !(tag q).any (fun t => isTelling t.2)) = true
          · rw [if_pos hq, if_pos hq, hwt, mul_comm]
          · rw [if_neg hq, if_neg hq]
  -- the sum of the losses
  have hnearAll := a_program_with_trees_near_the_undoing_after_its_good_paths_is_near_the_gate split3
    (repP (fun t : Option M2' × TryTag => isGate t.2) (R n) N) s ι tag endS K hW k fa fb hfab gz hgzU
    (fun q => clean (tag q) = true) (fun q => El (tag q))
    (fun q hq => by
      obtain ⟨-, -, hU, hV⟩ := hgoodCond q hq
      have hUu := diag_unit (listTurnU (tag q)) hU
      have hVu := diag_unit (listTurnV (tag q)) hV
      have hA : (Cu (Matrix.diagonal (listTurnU (tag q))))ᴴ * Cu (Matrix.diagonal (listTurnU (tag q))) = 1 :=
        hCuU _ hUu.1
      have hB : (Cv (Matrix.diagonal (listTurnV (tag q))))ᴴ *
          Cv (Matrix.diagonal (listTurnV (tag q))) = 1 :=
        hCvU _ hVu.1
      have s1 : Cu (Matrix.diagonal (listTurnU (tag q)))ᴴ * Cu (Matrix.diagonal (listTurnU (tag q))) = 1 := by
        rw [hCuM, hUu.1, hCu1]
      have s2 : Cv (Matrix.diagonal (listTurnV (tag q)))ᴴ *
          Cv (Matrix.diagonal (listTurnV (tag q))) = 1 := by
        rw [hCvM, hVu.1, hCv1]
      refine ⟨?_, ?_⟩
      · calc (fa q)ᴴ * fa q
            = gzᴴ * ((Cv (Matrix.diagonal (listTurnV (tag q))))ᴴ *
                ((Cu (Matrix.diagonal (listTurnU (tag q))))ᴴ * Cu (Matrix.diagonal (listTurnU (tag q)))) *
                Cv (Matrix.diagonal (listTurnV (tag q)))) * gz := by
              rw [hfaG q hq]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hA, Matrix.mul_one, hB, Matrix.mul_one, hgzU]
      · calc El (tag q) * fa q
            = Cv (Matrix.diagonal (listTurnV (tag q)))ᴴ *
                (Cu (Matrix.diagonal (listTurnU (tag q)))ᴴ * Cu (Matrix.diagonal (listTurnU (tag q)))) *
                Cv (Matrix.diagonal (listTurnV (tag q))) * gz := by
              rw [hEl, hfaG q hq]
              simp only [Matrix.mul_assoc]
          _ = gz := by rw [s1, Matrix.mul_one, s2, Matrix.one_mul])
    (δ / 2) ((1 - p) ^ N + N * (1 / 3 : ℝ) ^ n) hδ1.le
    (fun q hq => ((hk (tag q) (endS q)).1 (hgoodCond q hq)).2.2)
    (fun q hq => (hk (tag q) (endS q)).2 hq) htot hgood
  refine ⟨repP (fun t : Option M2' × TryTag => isGate t.2) (R n) N k s, ?_, ?_, ?_⟩
  · refine product_of_form_then split3 _ s ι tag endS K hW k (fun q => ⟨fa q, fb q, hfab q⟩) (fun q => ?_)
    by_cases hq : clean (tag q) = true
    · exact ((hk (tag q) (endS q)).1 (hgoodCond q hq)).1
    · rw [(hk (tag q) (endS q)).2 hq]
      exact done_productS split3 (endS q)
  · refine ends_of_form_then _ s ι tag endS K hW k Inv (fun q => ?_)
    by_cases hq : clean (tag q) = true
    · exact ((hk (tag q) (endS q)).1 (hgoodCond q hq)).2.1
    · rw [(hk (tag q) (endS q)).2 hq]
      exact fun _ => hInvE q
  · exact near_monoS split3 _ gz _ δ hnearAll (by linarith)

end APFSib.NearCZTwoThm

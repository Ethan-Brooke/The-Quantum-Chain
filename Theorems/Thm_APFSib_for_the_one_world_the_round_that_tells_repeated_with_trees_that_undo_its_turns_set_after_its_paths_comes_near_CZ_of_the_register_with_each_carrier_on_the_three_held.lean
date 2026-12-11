/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_the_round_that_tells_repeated_with_trees_that_undo_its_turns_set_after_its_paths_comes_near_CZ_of_the_register_with_each_carrier_on_the_three_held
title: For the one world, the round that tells, repeated, with trees that undo its turns set after its paths,
 comes near CZ of the register with each carrier, on the three held
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 11:34 Pacific: "proceed", to this seat's line on item 5, nearness to CZ of the
 register with a carrier, in row 232's form. This pass's rows: the sum of the losses, and the one world's
 repeated round with every path a diagonal beside the helper. The builder's rows 232 (chain_closureS, kronS_mul,
 kronS_mulVec, dot_kronvecS, onWay4_three, near_monoS, done_productS), 233 (onWay4_two_split, kron_reg_unitary and
 the register's trees), 236 (czR, czOn_zero_two, czOn_one_two, czR_unitary, kronS_diag_one) and 239
 (onWay4_zero_split, onWay4_one_split, kron_c0_unitary, kron_c1_unitary and the carriers' trees). Row 246.
status: PROVED. Statement 2 holds for every sem whose instruments 1 and 2 are the one world's x-reading and
 quarter word, with the one world's rule of meeting. Statements 3, 4 and 5 hold for every sem whose instruments
 0, 1 and 2 are the one world's clean gadget, x-reading and quarter word, with that rule: 3 for every Inv as it
 asks, 4 and 5 with no hypothesis on Inv left.
statement: in words.
 1. (kronS_smul_right, wt_kronvec, wt_kronS_mulVec, diag_unit) A multiple on the helper's side comes out; the
    weight of a vector on the held beside one on the helper is the product of their weights, and so after a map
    on each; a diagonal with entries of size one is unitary.
 2. (the_repeated_round_with_its_turns_undone_is_near_CZ) u is a number held, given with how a map on it sits on
    the three held, and gz is CZ of u with the register as it sits there. Inv says nothing of helper 3 and has
    the register and u at places of one parity; from every situation where Inv holds there are trees near every
    turn of u and of the register, in row 232's form. Then for every δ above nought, from every situation where
    Inv holds, there is a tree with leaves on the three held beside helper 3, ending where Inv holds, δ-near gz.
    The tree is the round that tells, repeated, with a tree near the undoing of its turns set after each path
    that stopped with no round whose reading tells, and nothing after any other.
 3. (for_the_one_world_CZ_of_the_register_with_each_carrier_is_approached) So for each carrier: for every δ above
    nought, from every situation where Inv holds, a tree in row 232's form δ-near CZ of the register with that
    carrier. Inv is asked to say nothing of helper 3, to have the register and each carrier at places of one
    parity, and to be kept when one of the three held moves to a place of the same parity.
 4. (for_the_one_world_where_the_three_held_share_a_parity_CZ_of_the_register_with_each_carrier_is_approached)
    With Inv "the two carriers and the register are at places of one parity": for each carrier and every δ above
    nought, from every situation where the three share a parity, a tree with leaves on the three held beside
    helper 3, ending where they still share it, δ-near CZ of the register with that carrier.
 5. (for_the_one_world_every_steered_turn_is_approached_with_no_hypothesis_on_CZ_left) The fit with the
    builder's row 236: its hypothesis on the two CZs is met by 4, so every steered turn is approached from every
    situation where the three held share a parity, with no hypothesis on CZ left.
note: 3 and 4 are the hypothesis of the builder's row 236, for the one world's rule of meeting. That a sem with
 these instruments exists is shown in the assembly on rank four for the one world's joint, not here. The trees
 after the paths are chosen, not built: each is one whose being the builder's rows 232, 233 and 239 give. The
 number of rounds and the depth of undo are chosen from δ and the share p of the two situations; p is above
 nought and is not bounded below here over situations. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_every_path_of_the_round_that_tells_once_or_repeated_is_a_diagonal_on_the_two_numbers_sides_beside_a_map_on_the_helper_with_the_turns_and_shares_as_before
import Theorems.Thm_APFSib_a_program_whose_good_paths_are_weight_keeping_with_a_tree_near_a_map_that_brings_each_to_the_gate_set_after_it_is_near_the_gate_by_the_trees_nearness_and_twice_the_weight_off_them
import Theorems.Thm_APFOne_four_CZs_of_the_register_with_the_carriers_and_turns_of_the_register_between_give_any_steered_turn_and_reading_the_register_gives_any_diagonal_pair
import Theorems.Thm_APFOne_trees_of_the_gadget_and_quarter_word_lifted_to_a_carrier_on_the_three_held_come_near_its_every_turn_from_every_start_of_helper_3

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Parity APFPaper6.TurnRule3 APFSib.ResRetry APFSib.BridgeThm APFSib.Telling APFSib.Repeat APFSib.TellRound APFSib.TellRepeat
  APFOne.Chain APFOne.Split APFOne.SplitThm APFOne.Steer APFSib.AfterProgThm APFSib.LossSumThm
  APFSib.OneWorldDiagPathThm

namespace APFSib.NearCZThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

theorem kronS_smul_right {X Y : Type} (σ : W4 ≃ X × Y) (Am : Matrix X X ℂ) (c : ℂ) (Bm : Matrix Y Y ℂ) :
    kronS σ Am (c • Bm) = c • kronS σ Am Bm := by
  ext p q
  simp only [kronS, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem wt_kronvec {X Y : Type} [Fintype X] [Fintype Y] (σ : W4 ≃ X × Y) (a : X → ℂ) (b : Y → ℂ) :
    wt (fun q : W4 => a (σ q).1 * b (σ q).2) = wtF a * wtF b := by
  apply Complex.ofReal_injective
  rw [wt_eq, dot_kronvecS, Complex.ofReal_mul]

theorem wt_kronS_mulVec {X Y : Type} [Fintype X] [Fintype Y] (σ : W4 ≃ X × Y) (Am : Matrix X X ℂ)
    (Bm : Matrix Y Y ℂ) (v : X → ℂ) (w : Y → ℂ) :
    wt (kronS σ Am Bm *ᵥ fun q : W4 => v (σ q).1 * w (σ q).2) = wtF (Am *ᵥ v) * wtF (Bm *ᵥ w) := by
  rw [kronS_mulVec, wt_kronvec]

theorem diag_unit (g : Fin 2 → ℂ) (h : ∀ a, ‖g a‖ = 1) :
    (Matrix.diagonal g)ᴴ * Matrix.diagonal g = 1 ∧ Matrix.diagonal g * (Matrix.diagonal g)ᴴ = 1 := by
  have e1 : ∀ a, star (g a) * g a = 1 := fun a => by
    rw [Complex.star_def, Complex.conj_mul', h a]
    simp
  have e2 : ∀ a, g a * star (g a) = 1 := fun a => by rw [mul_comm, e1 a]
  refine ⟨?_, ?_⟩
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact e1 a
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact e2 a

/-- **The repeated round with its turns undone is near CZ.** -/
theorem the_repeated_round_with_its_turns_undone_is_near_CZ (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (u : Fin 4) (hu : u ≠ 3) (su : W8 → Fin 2) (hsu : ∀ w : W4, side4 u w = su (split3 w).1)
    (Cu : M2' → Matrix W8 W8 ℂ) (hCu : ∀ Km : M2', onWay4 u Km = kronS split3 (Cu Km) 1)
    (hCuU : ∀ V : M2', Vᴴ * V = 1 → (Cu V)ᴴ * Cu V = 1)
    (hCuM : ∀ Am Bm : M2', Cu Am * Cu Bm = Cu (Am * Bm)) (hCu1 : Cu 1 = 1)
    (gz : Matrix W8 W8 ℂ) (hgz : czOn u 2 = kronS split3 gz 1) (hgzU : gzᴴ * gz = 1)
    (Inv : (Fin 4 → Sit) → Prop) (hPar : ∀ s, Inv s → par (s 2).2.2 = par (s u).2.2)
    (hInv3 : ∀ s e : Fin 4 → Sit, Inv s → (∀ j, j ≠ 3 → e j = s j) → Inv e)
    (hTreeU : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (Cu V))
    (hTreeR : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (APFTarget.kron (1 : M4) V))
    (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → Sit) (hs : Inv s) :
    ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
      ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t gz := by
  classical
  have hv : (2 : Fin 4) ≠ 3 := by decide
  obtain ⟨R, hR⟩ := for_the_one_world_every_path_of_the_round_that_tells_repeated_is_a_diagonal_beside_the_helper
    sem h1 h2 u 2 hu hv
  obtain ⟨p, hp, hp1, hall⟩ := hR (s u) (s 2) (hPar s hs)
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
        APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q))) * gz) := by
    intro q
    by_cases hq : clean (tag q) = true
    · obtain ⟨hst, hbd⟩ := hcl _ hq
      obtain ⟨-, -, c, X, hX⟩ := hClean _ (hmem q) hst hbd
      have hX' : K q = c • (onWay4 u (Matrix.diagonal (listTurnU (tag q))) *
          onWay4 2 (Matrix.diagonal (listTurnV (tag q))) * czOn u 2 * onWay4 3 X) := hX
      refine ⟨Cu (Matrix.diagonal (listTurnU (tag q))) *
        APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q))) * gz, c • X, ?_, fun _ => rfl⟩
      rw [hX', hCu, APFOne.RegisterThm.onWay4_two_split, hgz, onWay4_three, kronS_mul, kronS_mul, kronS_mul,
        kronS_smul_right]
      simp only [Matrix.one_mul, Matrix.mul_one]
    · obtain ⟨d, X, hX⟩ := hDiag _ (hmem q)
      have hX' : K q = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 2 w)) * onWay4 3 X := hX
      refine ⟨Matrix.diagonal fun x : W8 => d (su x) x.2, X, ?_, fun h => absurd h hq⟩
      have e : (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 2 w)) =
          kronS split3 (Matrix.diagonal fun x : W8 => d (su x) x.2) 1 := by
        rw [APFOne.SteerThm.kronS_diag_one]
        congr 1
        funext w
        rw [hsu w]
        rfl
      rw [hX', e, onWay4_three, kronS_mul, Matrix.one_mul, Matrix.mul_one]
  choose fa fb hfab hfaG using hprod
  -- the gates near which there are trees, and their products
  have hc : ∀ (s' : Fin 4 → Sit) b, ∑ j, ((jsem4 sem oneWorldMeets s' b).K j)ᴴ *
      (jsem4 sem oneWorldMeets s' b).K j = 1 := fun s' b => APFSib.ResWorldThm.jsem4_complete sem oneWorldMeets s' b
  have hclo := chain_closureS split3 hc Inv
    {g : Matrix W8 W8 ℂ | (∃ V : M2', Vᴴ * V = 1 ∧ g = Cu V) ∨
      (∃ V : M2', Vᴴ * V = 1 ∧ g = APFTarget.kron (1 : M4) V)}
    (fun g hg => by
      rcases hg with ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩
      · exact ⟨hCuU V hV, hTreeU V hV⟩
      · exact ⟨APFOne.RegisterThm.kron_reg_unitary V hV, hTreeR V hV⟩)
  obtain ⟨El, hEl⟩ : ∃ El : List (Option M2' × TryTag) → Matrix W8 W8 ℂ,
      El = fun l => APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV l))ᴴ *
        Cu (Matrix.diagonal (listTurnU l))ᴴ := ⟨_, rfl⟩
  have hδ1 : 0 < δ / 2 := by positivity
  have hex : ∀ (l : List (Option M2' × TryTag)) (e : Fin 4 → Sit),
      (clean l = true ∧ Inv e ∧ (∀ a, ‖listTurnU l a‖ = 1) ∧ (∀ a, ‖listTurnV l a‖ = 1)) →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) e,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 (δ / 2) t (El l) := fun l e hc' => by
    have hmemE : El l ∈ Submonoid.closure {g : Matrix W8 W8 ℂ | (∃ V : M2', Vᴴ * V = 1 ∧ g = Cu V) ∨
        (∃ V : M2', Vᴴ * V = 1 ∧ g = APFTarget.kron (1 : M4) V)} := by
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
      have hB : (APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q))))ᴴ *
          APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q))) = 1 :=
        APFOne.RegisterThm.kron_reg_unitary _ hVu.1
      have s1 : Cu (Matrix.diagonal (listTurnU (tag q)))ᴴ * Cu (Matrix.diagonal (listTurnU (tag q))) = 1 := by
        rw [hCuM, hUu.1, hCu1]
      have s2 : APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q)))ᴴ *
          APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q))) = 1 := by
        rw [APFSib.ResWorldThm.kron_mulG, Matrix.one_mul, hVu.1, APFSib.ResWorldThm.kron_one_oneG]
      refine ⟨?_, ?_⟩
      · calc (fa q)ᴴ * fa q
            = gzᴴ * ((APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q))))ᴴ *
                ((Cu (Matrix.diagonal (listTurnU (tag q))))ᴴ * Cu (Matrix.diagonal (listTurnU (tag q)))) *
                APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q)))) * gz := by
              rw [hfaG q hq]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hA, Matrix.mul_one, hB, Matrix.mul_one, hgzU]
      · calc El (tag q) * fa q
            = APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q)))ᴴ *
                (Cu (Matrix.diagonal (listTurnU (tag q)))ᴴ * Cu (Matrix.diagonal (listTurnU (tag q)))) *
                APFTarget.kron (1 : M4) (Matrix.diagonal (listTurnV (tag q))) * gz := by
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

/-- **For the one world, CZ of the register with each carrier is approached,** in row 232's form. -/
theorem for_the_one_world_CZ_of_the_register_with_each_carrier_is_approached
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (Inv : (Fin 4 → Sit) → Prop)
    (hPar0 : ∀ s, Inv s → par (s 2).2.2 = par (s 0).2.2)
    (hPar1 : ∀ s, Inv s → par (s 2).2.2 = par (s 1).2.2)
    (hInv3 : ∀ s e : Fin 4 → Sit, Inv s → (∀ j, j ≠ 3 → e j = s j) → Inv e)
    (hInv0 : ∀ (s : Fin 4 → Sit) (y : Sit), par y.2.2 = par (s 0).2.2 → Inv s → Inv (Function.update s 0 y))
    (hInv1 : ∀ (s : Fin 4 → Sit) (y : Sit), par y.2.2 = par (s 1).2.2 → Inv s → Inv (Function.update s 1 y))
    (hInv2 : ∀ (s : Fin 4 → Sit) (y : Sit), par y.2.2 = par (s 2).2.2 → Inv s → Inv (Function.update s 2 y)) :
    ∀ i : Fin 2, ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (czR i) := by
  intro i δ hδ s hs
  have hTreeR : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (APFTarget.kron (1 : M4) V) :=
    fun V hV δ hδ s hs =>
      APFOne.RegisterThm.for_the_one_world_every_turn_of_the_register_is_approached sem h0 h2 oneWorldMeets Inv
        hInv2 V hV δ hδ s hs
  have hTreeC := fun (V : M2') (hV : Vᴴ * V = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → Sit) (hs : Inv s) =>
    APFOne.CarrierThm.for_the_one_world_every_turn_of_a_carrier_is_approached_on_the_three_held sem h0 h2
      oneWorldMeets Inv hInv0 hInv1 V hV δ hδ s hs
  fin_cases i
  · exact the_repeated_round_with_its_turns_undone_is_near_CZ sem h1 h2 0 (by decide) (fun x => x.1.1)
      (fun _ => rfl) (fun Km => APFTarget.kron (APFTarget.kron Km (1 : M2')) (1 : M2'))
      APFOne.CarrierThm.onWay4_zero_split (fun V hV => APFOne.CarrierThm.kron_c0_unitary V hV)
      (fun Am Bm => by simp only [APFSib.ResWorldThm.kron_mulG, Matrix.one_mul])
      (by simp only [APFSib.ResWorldThm.kron_one_oneG])
      (czR 0) APFOne.SteerThm.czOn_zero_two (APFOne.SteerThm.czR_unitary 0) Inv hPar0 hInv3
      (fun V hV δ hδ s hs => (hTreeC V hV δ hδ s hs).1) hTreeR δ hδ s hs
  · exact the_repeated_round_with_its_turns_undone_is_near_CZ sem h1 h2 1 (by decide) (fun x => x.1.2)
      (fun _ => rfl) (fun Km => APFTarget.kron (APFTarget.kron (1 : M2') Km) (1 : M2'))
      APFOne.CarrierThm.onWay4_one_split (fun V hV => APFOne.CarrierThm.kron_c1_unitary V hV)
      (fun Am Bm => by simp only [APFSib.ResWorldThm.kron_mulG, Matrix.one_mul])
      (by simp only [APFSib.ResWorldThm.kron_one_oneG])
      (czR 1) APFOne.SteerThm.czOn_one_two (APFOne.SteerThm.czR_unitary 1) Inv hPar1 hInv3
      (fun V hV δ hδ s hs => (hTreeC V hV δ hδ s hs).2) hTreeR δ hδ s hs

/-- **For the one world, where the three held share a parity, CZ of the register with each carrier is
approached,** and the tree ends where they still share it. -/
theorem for_the_one_world_where_the_three_held_share_a_parity_CZ_of_the_register_with_each_carrier_is_approached
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) :
    ∀ i : Fin 2, ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit,
      (par (s 0).2.2 = par (s 2).2.2 ∧ par (s 1).2.2 = par (s 2).2.2) →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧
        EndsIn (fun e : Fin 4 → Sit => par (e 0).2.2 = par (e 2).2.2 ∧ par (e 1).2.2 = par (e 2).2.2) t ∧
        NearS split3 δ t (czR i) :=
  for_the_one_world_CZ_of_the_register_with_each_carrier_is_approached sem h0 h1 h2
    (fun e => par (e 0).2.2 = par (e 2).2.2 ∧ par (e 1).2.2 = par (e 2).2.2)
    (fun _ h => h.1.symm) (fun _ h => h.2.symm)
    (fun s e h he => by
      rw [he 0 (by decide), he 1 (by decide), he 2 (by decide)]
      exact h)
    (fun s y hy h => ⟨by
        rw [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
        exact hy.trans h.1, by
        rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
        exact h.2⟩)
    (fun s y hy h => ⟨by
        rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
        exact h.1, by
        rw [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
        exact hy.trans h.2⟩)
    (fun s y hy h => ⟨by
        rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), Function.update_self]
        exact h.1.trans hy.symm, by
        rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self]
        exact h.2.trans hy.symm⟩)

/-- **The fit with the builder's row 236.** With the theorem above for its hypothesis on the two CZs, every
steered turn is approached where the three held share a parity. -/
theorem for_the_one_world_every_steered_turn_is_approached_with_no_hypothesis_on_CZ_left
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (θ : Fin 2 × Fin 2 → ℝ) (ε : ℝ) (hε : 0 < ε) (s : Fin 4 → Sit)
    (hs : par (s 0).2.2 = par (s 2).2.2 ∧ par (s 1).2.2 = par (s 2).2.2) :
    ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
      ProductLeavesS split3 t ∧
      EndsIn (fun e : Fin 4 → Sit => par (e 0).2.2 = par (e 2).2.2 ∧ par (e 1).2.2 = par (e 2).2.2) t ∧
      ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ) (i i' : W8),
        ‖(chanS split3 t w ρ - ((wtF w : ℝ) : ℂ) • (steer θ * ρ * (steer θ)ᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
          ε * wtF w * ∑ a, ∑ b, ‖ρ a b‖ :=
  APFOne.SteerThm.for_the_one_world_given_the_register_carrier_CZs_every_steered_turn_is_approached sem h0 h2
    oneWorldMeets (fun e => par (e 0).2.2 = par (e 2).2.2 ∧ par (e 1).2.2 = par (e 2).2.2)
    (fun s y hy h => ⟨by
        rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), Function.update_self]
        exact h.1.trans hy.symm, by
        rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_self]
        exact h.2.trans hy.symm⟩)
    (for_the_one_world_where_the_three_held_share_a_parity_CZ_of_the_register_with_each_carrier_is_approached
      sem h0 h1 h2)
    θ ε hε s hs

end APFSib.NearCZThm

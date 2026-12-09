/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_worlds_sem_and_rule_of_meeting_where_the_register_and_carrier_1_sit_at_carrier_0s_parity_the_CZs_are_approached_and_the_diagonal_pairs_instrument_asks_nothing_of_CZ
title: For the one world's sem and rule of meeting, where the register and carrier 1 sit at carrier 0's parity,
 the CZs are approached and the diagonal pair's instrument asks nothing of CZ
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 12:01 Pacific: "proceed", to this seat's line on reading the builder's rows 247 to
 250 and then stating row 254 with his Inv. Row 254 (for_the_one_world_CZ_of_the_register_with_each_carrier_is_
 approached, for every Inv that meets its asks). The builder's row 250 (pass 330: held3_reg, held3_c0, held3_c1,
 held3_of_fixed and its last theorem), which rests on his rows 247 to 249.
status: PROVED. The first theorem holds for every sem whose instruments 0, 1 and 2 are the one world's clean
 gadget, x-reading and quarter word, with the one world's rule of meeting. The second holds for every sem whose
 four instruments are the one world's. The third says there is such a sem and has no hypothesis left.
statement: in words. Inv is the builder's of row 250: the register and carrier 1 each have a place of carrier 0's
 parity.
 1. (for_the_one_world_under_the_builders_Inv_CZ_of_the_register_with_each_carrier_is_approached) For each
    carrier and every δ above nought, from every situation where Inv holds, there is a tree with leaves on the
    three held beside helper 3, ending where Inv holds, δ-near CZ of the register with that carrier, in row
    232's form. It is row 254's statement for every Inv, with the builder's four lemmas for its asks.
 2. (for_every_sem_of_the_one_worlds_four_instruments_the_diagonal_pairs_instrument_asks_nothing_of_CZ) For
    every sem whose four instruments are the one world's clean gadget, x-reading, quarter word and weak gadget,
    with the one world's rule of meeting: for every θ, every ε above nought and every situation s where Inv
    holds, the conclusion of the builder's row 249 holds with no hypothesis on CZ. That is: a tree t from s with
    leaves on the three held beside helper 3, ending where Inv holds, and at every situation a labelled tree
    with two answers that leaves all but the register where they were, such that for every F on the carriers
    the sum, over the graft's leaves with answer o and the helpers' last corners, of Cᴴ F C is at most ε Σ|F|
    from D_o F D_o, and the joint's effect at answer o is at most ε from D_o D_o, entry by entry. D_0 is
    diag(cos θ) and D_1 is diag(sin θ) over the carriers' corners.
 3. (for_the_one_worlds_sem_and_rule_of_meeting_the_diagonal_pairs_instrument_asks_nothing_of_CZ) There is such
    a sem, and for it 1 and the conclusion of 2 hold.
note: The second theorem is the builder's row 249 called with the first for its hypothesis, and the third is his
 row 250 called with it. Neither says that the graft ends where Inv holds: the readings may move the register.
 Nothing here says more than rows 249 and 254 do of the size of the trees. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_the_round_that_tells_repeated_with_trees_that_undo_its_turns_set_after_its_paths_comes_near_CZ_of_the_register_with_each_carrier_on_the_three_held
import Theorems.Thm_APFOne_the_three_held_sharing_a_parity_is_kept_by_their_moves_of_one_parity_and_by_paths_that_move_only_helper_3_so_the_one_worlds_sem_gives_the_instrument_given_the_CZs

set_option autoImplicit false

open Matrix APFOne.Split APFOne.Steer APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.Fragment
  APFSib.LabelTree APFOne.Chain APFSib.JointFrag

namespace APFSib.NearCZHeldThm
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry

/-- **Row 254 with the builder's Inv.** -/
theorem for_the_one_world_under_the_builders_Inv_CZ_of_the_register_with_each_carrier_is_approached
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) :
    ∀ i : Fin 2, ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit,
      par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2 →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧
        EndsIn (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) t ∧
        NearS split3 δ t (czR i) :=
  APFSib.NearCZThm.for_the_one_world_CZ_of_the_register_with_each_carrier_is_approached sem h0 h1 h2
    (fun e => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2)
    (fun _ h => h.2) (fun _ h => h.2.trans h.1.symm)
    (fun s e h he => APFOne.HeldParityThm.held3_of_fixed s e he h)
    (fun s y hy h => APFOne.HeldParityThm.held3_c0 s y hy h)
    (fun s y hy h => APFOne.HeldParityThm.held3_c1 s y hy h)
    (fun s y hy h => APFOne.HeldParityThm.held3_reg s y hy h)

/-- **For every sem with the one world's four instruments: the diagonal pair's instrument, with no hypothesis on
CZ.** The builder's row 249, called with the first theorem and his `held3_reg`. -/
theorem for_every_sem_of_the_one_worlds_four_instruments_the_diagonal_pairs_instrument_asks_nothing_of_CZ
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) :
    ∀ (θ : Fin 2 × Fin 2 → ℝ) (ε : ℝ), 0 < ε → ∀ s : Fin 4 → Sit,
      par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2 →
    ∃ (t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s)
      (f : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) 2 s'),
      ProductLeavesS split3 t ∧
      EndsIn (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) t ∧
      (∀ s' l i', i' ≠ 2 → leafEndM (bare (f s')) l i' = s' i') ∧
      (∀ (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (o : Fin 2) (c c' : Fin 2 × Fin 2),
        ‖((∑ q : Fin (leafNM (bare (graftL t f))) × (Fin 2 × Fin 2), if labelOf (graftL t f) q.1 = o then
            (readOut q.2 * leafKM (bare (graftL t f)) q.1 * helpersIn)ᴴ * F *
              (readOut q.2 * leafKM (bare (graftL t f)) q.1 * helpersIn) else 0) -
          (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) *
            F * (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ)
              else ((Real.sin (θ p) : ℝ) : ℂ)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) c c'‖ ≤
          ε * ∑ a, ∑ b, ‖F a b‖) ∧
      (∀ (o : Fin 2) (c c' : Fin 2 × Fin 2),
        ‖(jointEffOp (bare (graftL t f)) (fun l => decide (labelOf (graftL t f) l = o)) -
          (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) *
            (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ)
              else ((Real.sin (θ p) : ℝ) : ℂ)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) c c'‖ ≤ ε) :=
  fun θ ε hε s hs =>
    APFOne.InstrLeavesThm.for_the_one_world_given_the_register_carrier_CZs_a_labelled_tree_gives_the_carriers_any_diagonal_pair_as_an_instrument_on_its_own_leaves
      sem h0 h1 h2 h3 oneWorldMeets _ (fun s y hy hs => APFOne.HeldParityThm.held3_reg s y hy hs)
      (for_the_one_world_under_the_builders_Inv_CZ_of_the_register_with_each_carrier_is_approached sem h0 h1 h2)
      θ ε hε s hs

/-- **There is such a sem.** The builder's row 250, called with the first theorem. -/
theorem for_the_one_worlds_sem_and_rule_of_meeting_the_diagonal_pairs_instrument_asks_nothing_of_CZ :
    ∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      (∀ i : Fin 2, ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit,
        par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2 →
        ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
          ProductLeavesS split3 t ∧
          EndsIn (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) t ∧
          NearS split3 δ t (czR i)) ∧
      ∀ (θ : Fin 2 × Fin 2 → ℝ) (ε : ℝ), 0 < ε → ∀ s : Fin 4 → Sit,
        par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2 →
      ∃ (t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s)
        (f : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) 2 s'),
        ProductLeavesS split3 t ∧
        EndsIn (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) t ∧
        (∀ s' l i', i' ≠ 2 → leafEndM (bare (f s')) l i' = s' i') ∧
        (∀ (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (o : Fin 2) (c c' : Fin 2 × Fin 2),
          ‖((∑ q : Fin (leafNM (bare (graftL t f))) × (Fin 2 × Fin 2), if labelOf (graftL t f) q.1 = o then
              (readOut q.2 * leafKM (bare (graftL t f)) q.1 * helpersIn)ᴴ * F *
                (readOut q.2 * leafKM (bare (graftL t f)) q.1 * helpersIn) else 0) -
            (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) *
              F * (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ)
                else ((Real.sin (θ p) : ℝ) : ℂ)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) c c'‖ ≤
            ε * ∑ a, ∑ b, ‖F a b‖) ∧
        (∀ (o : Fin 2) (c c' : Fin 2 × Fin 2),
          ‖(jointEffOp (bare (graftL t f)) (fun l => decide (labelOf (graftL t f) l = o)) -
            (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) *
              (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ)
                else ((Real.sin (θ p) : ℝ) : ℂ)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) c c'‖ ≤ ε) := by
  obtain ⟨sem, h0, h1, h2, h3, H⟩ :=
    APFOne.HeldParityThm.for_the_one_worlds_sem_with_the_three_held_sharing_a_parity_given_the_register_carrier_CZs_the_instrument
  have hcz := for_the_one_world_under_the_builders_Inv_CZ_of_the_register_with_each_carrier_is_approached
    sem h0 h1 h2
  exact ⟨sem, h0, h1, h2, h3, hcz, fun θ ε hε s hs => H oneWorldMeets hcz θ ε hε s hs⟩

end APFSib.NearCZHeldThm

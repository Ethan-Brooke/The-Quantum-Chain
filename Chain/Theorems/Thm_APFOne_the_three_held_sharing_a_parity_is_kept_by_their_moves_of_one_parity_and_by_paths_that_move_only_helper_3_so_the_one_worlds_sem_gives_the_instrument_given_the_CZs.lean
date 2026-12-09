/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 330, 2026-12-01; not gated, not reviewed)
name: APFOne_the_three_held_sharing_a_parity_is_kept_by_their_moves_of_one_parity_and_by_paths_that_move_only_helper_3_so_the_one_worlds_sem_gives_the_instrument_given_the_CZs
title: The three held sharing a parity is kept by their moves of one parity and by paths that move only helper 3;
 so the one world's sem gives the instrument, given the CZs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 11:34 Pacific: "see note from sib and proceed". Sib's reading
 of row 239 at 10:20, point 3 (one Inv serves rows 233, 236 and 239: the three held share a parity, nothing said of
 helper 3) and her NOTE of 11:00, section 4, item 4 (a sem with instruments 0, 1 and 2 all the one world's). Row
 249 (pass 329: its last theorem). Sib's M4 (APFSib.WorldClosure:
 the_one_worlds_four_instruments_give_the_labelled_trees_a_sound_representation_meeting_the_closure_reading).
status: PROVED, from the files named; the last theorem is conditional on trees near the register's CZ with each
 carrier, under this Inv.
statement: in words. Inv: the register and carrier 1 each have a place of carrier 0's parity.
 1. (held3_reg, held3_c0, held3_c1) Inv is kept when the register, carrier 0 or carrier 1 moves to a place of its
    own place's parity: the hypotheses on Inv of rows 233, 236, 239, 248 and 249.
 2. (held3_of_fixed) Inv holds at every end that leaves the three held where they were, as every path of Sib's
    rounds does (rows 235, 238, 243 and 245).
 3. (the last theorem) There is a sem whose four instruments are the one world's clean gadget, x-reading, quarter
    word and weak gadget, and for it, for every rule of meeting: given trees near the register's CZ with each
    carrier from every s where Inv holds, ending where Inv holds, row 249's instrument holds from every s where
    Inv holds.
note: It is glue for the assembly (item 8): one sem and one Inv for the rows on both sides. Not said: trees near the
 CZs (Sib's item 5); the measurement clause (item 7). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOne_a_labelled_tree_set_at_a_trees_ends_sums_its_leaves_through_the_first_trees_and_for_the_one_world_the_carriers_maps_on_each_answer_are_the_diagonal_pairs_instrument

set_option autoImplicit false

open Matrix APFOne.Split APFOne.Steer APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.Fragment
  APFSib.LabelTree APFOne.Chain APFSib.JointFrag

namespace APFOne.HeldParityThm
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

theorem held3_reg (s : Fin 4 → Sit) (y : Sit) (hy : par y.2.2 = par (s 2).2.2)
    (hs : par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2) :
    par (Function.update s 2 y 1).2.2 = par (Function.update s 2 y 0).2.2 ∧
      par (Function.update s 2 y 2).2.2 = par (Function.update s 2 y 0).2.2 := by
  simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 4) ≠ 2 by decide),
    Function.update_of_ne (show (0 : Fin 4) ≠ 2 by decide)]
  exact ⟨hs.1, hy.trans hs.2⟩

theorem held3_c0 (s : Fin 4 → Sit) (y : Sit) (hy : par y.2.2 = par (s 0).2.2)
    (hs : par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2) :
    par (Function.update s 0 y 1).2.2 = par (Function.update s 0 y 0).2.2 ∧
      par (Function.update s 0 y 2).2.2 = par (Function.update s 0 y 0).2.2 := by
  simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide)]
  exact ⟨hs.1.trans hy.symm, hs.2.trans hy.symm⟩

theorem held3_c1 (s : Fin 4 → Sit) (y : Sit) (hy : par y.2.2 = par (s 1).2.2)
    (hs : par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2) :
    par (Function.update s 1 y 1).2.2 = par (Function.update s 1 y 0).2.2 ∧
      par (Function.update s 1 y 2).2.2 = par (Function.update s 1 y 0).2.2 := by
  simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide),
    Function.update_of_ne (show (2 : Fin 4) ≠ 1 by decide)]
  exact ⟨hy.trans hs.1, hs.2⟩

theorem held3_of_fixed (s e : Fin 4 → Sit) (he : ∀ i, i ≠ 3 → e i = s i)
    (hs : par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2) :
    par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2 := by
  rw [he 0 (by decide), he 1 (by decide), he 2 (by decide)]
  exact hs

theorem for_the_one_worlds_sem_with_the_three_held_sharing_a_parity_given_the_register_carrier_CZs_the_instrument :
    ∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ∀ meets : Sit → Sit → Bool,
      (∀ i : Fin 2, ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit,
        par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2 →
        ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
          ProductLeavesS split3 t ∧
          EndsIn (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) t ∧
          NearS split3 δ t (czR i)) →
      ∀ (θ : Fin 2 × Fin 2 → ℝ) (ε : ℝ), 0 < ε → ∀ s : Fin 4 → Sit,
        par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2 →
      ∃ (t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
        (f : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) 2 s'),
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
  obtain ⟨sem, h0, h1, h2, h3, -⟩ :=
    APFSib.WorldClosure.the_one_worlds_four_instruments_give_the_labelled_trees_a_sound_representation_meeting_the_closure_reading
  refine ⟨sem, h0, h1, h2, h3, fun meets hcz θ ε hε s hs => ?_⟩
  exact APFOne.InstrLeavesThm.for_the_one_world_given_the_register_carrier_CZs_a_labelled_tree_gives_the_carriers_any_diagonal_pair_as_an_instrument_on_its_own_leaves
    sem h0 h1 h2 h3 meets _ (fun s y hy hs => held3_reg s y hy hs) hcz θ ε hε s hs

end APFOne.HeldParityThm

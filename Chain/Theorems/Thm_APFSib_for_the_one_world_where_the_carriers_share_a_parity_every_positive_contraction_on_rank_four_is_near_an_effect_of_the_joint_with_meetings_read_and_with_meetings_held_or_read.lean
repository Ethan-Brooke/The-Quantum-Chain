/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_for_the_one_world_where_the_carriers_share_a_parity_every_positive_contraction_on_rank_four_is_near_an_effect_of_the_joint_with_meetings_read_and_with_meetings_held_or_read
title: For the one world, where the carriers share a parity, every positive contraction on rank four is near an
 effect of the joint fragment, with meetings read and with meetings held or read: the effect clause of the closure
 reading on rank four, with no hypothesis beyond the shared parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 20:08 Pacific: "Proceed". The builder's MSG_325 (20:09): the form hE on the named
 effect maps, and pass 319's the_one_worlds_gate_trees. This seat's effect clause given the gate trees (20:45).
 Row 171 (every_positive_contraction_near_an_effect_whose_misses_turn_by_any_unitary); rows 160 and 171's shapes
 (gadget_turn_shape, xread_reading_shape, quarterRaw_shape), read here on a raw instrument as the builder's pass 313
 reads them.
status: PROVED, with no hypothesis beyond the shared parity.
statement: in words.
 1. (gadget_eff_shape_raw, xread_eff_shape_raw, quarter_eff_shape_raw) A raw instrument that is the world's clean
    gadget, x-reading or quarter word at a situation has the shape of a turn that never comes back, a reading along
    the second axis, or a balanced quarter turn whose misses turn by a unitary.
 2. (the_one_worlds_yes_no_trees_come_near_every_positive_contraction) For every sem whose instruments 0, 1 and 2
    are the one world's clean gadget, x-reading and quarter word, at every situation of one number, a yes/no tree's
    eff comes near every positive contraction on rank two.
 3. (for_the_one_world_the_effect_clause_holds_on_rank_four_with_meetings_read_and_with_meetings_held_or_read) For
    every such sem, under the meeting rule of one place and one context, at every s0 whose carriers share a parity:
    every positive contraction on Fin 4 is ε-near the joint fragment's effect matrix of some effect, read on the
    corners; with meetings read, and with meetings held or read. These are the forms hE of the builder's pass 319.
note: The measurement clause is not claimed, and is not a port of this (MSG_326, point 3). It holds at starts whose
 carriers share a parity; row 182 bounds the gates it rests on. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_given_trees_near_each_gate_and_yes_no_trees_near_every_positive_contraction_on_one_number_every_positive_contraction_on_rank_four_is_near_an_effect_of_the_joint_read_and_held
import Theorems.Thm_APFOne_for_the_one_world_where_the_carriers_share_a_parity_trees_come_near_each_gate_and_the_joint_on_its_named_representation_meets_the_far_end_as_ruled_given_two_clauses
import Theorems.Thm_APFSib_the_one_worlds_clean_gadget_x_reading_quarter_word_and_weak_gadget_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_closure_reading_measurements_included

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResRetry APFSib.JointBridge
  APFSib.JointFrag APFSib.JointFragH APFSib.HoldWorld APFSib.TwoPairs APFPaper6.TurnRule3 APFPaper6.MarkGrid
  APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Parity

namespace APFSib.OneWorldEffThm

theorem gadget_eff_shape_raw (s : Sit) (R : RawInst Sit) (hR : R = worldGadget s) :
    ∃ (w : Fin R.n → ℝ) (u : Fin R.n → ℂ) (j0 : Fin R.n),
      (∀ j, R.next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j F, (R.K j)ᴴ * F * R.K j = ((w j : ℝ) : ℂ) • ((D (u j))ᴴ * F * D (u j)) := by
  subst hR
  rw [worldGadget_eq]
  obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
  exact gadget_turn_shape (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2
    (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB hfree (normSq_scale _ (gTotal_pos s))

theorem xread_eff_shape_raw (s : Sit) (R : RawInst Sit) (hR : R = worldXread s) :
    ∃ (v : ℂ) (wR : Fin R.n → ℝ) (pos : Fin R.n → Bool) (x : Fin R.n → (Fin 2 → ℂ)),
      ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
      ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
      ∀ j F, PCf F → (R.K j)ᴴ * F * R.K j =
        ((wR j * (form F (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v) := by
  subst hR
  rw [worldXread_eq]
  obtain ⟨hA, hB, hv⟩ := readCoin_fit s.2.1 s.2.2
  exact xread_reading_shape (s.2.1 + 1) (qAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1))
    (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
    (fun q => (s.1, s.2.1 + 1, q)) hA hB hv (normSq_scale 8 (by norm_num))

theorem quarter_eff_shape_raw (s : Sit) (R : RawInst Sit) (hR : R = quarterRaw s) :
    ∃ (m m' : ℕ) (e : Fin R.n ≃ Fin m ⊕ Fin m') (Qm : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (Wm : Fin m' → M2),
      Qmᴴ * Qm = 1 ∧ Complex.normSq (Qm 0 0) = 1 / 2 ∧ Complex.normSq (Qm 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ 2 / 3 ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, (Wm i)ᴴ * Wm i = 1) ∧
      (∀ i F, (R.K (e.symm (Sum.inl i)))ᴴ * F * R.K (e.symm (Sum.inl i)) =
        ((wS i : ℝ) : ℂ) • ((D (α i) * Qm * D (β i))ᴴ * F * (D (α i) * Qm * D (β i)))) ∧
      (∀ i F, (R.K (e.symm (Sum.inr i)))ᴴ * F * R.K (e.symm (Sum.inr i)) =
        ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * F * Wm i)) := by
  subst hR
  exact quarterRaw_shape s

/-- **The one world's yes/no trees come near every positive contraction on rank two,** at every situation of one
number, for every sem whose instruments 0, 1 and 2 are the clean gadget, the x-reading and the quarter word. -/
theorem the_one_worlds_yes_no_trees_come_near_every_positive_contraction (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (x : Sit) (F : M2) (hF : APFTarget.PosContraction F) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Tree (fun _ => Fin 4) sem x, APFTarget.Near ε (eff t) F := by
  refine every_positive_contraction_near_an_effect_whose_misses_turn_by_any_unitary (2 / 3) (by norm_num)
    (fun s => ?_) (fun s => ?_) (fun s => ?_) F hF x ε hε
  · obtain ⟨w, u, j0, hh⟩ := gadget_eff_shape_raw s _ (h0 s)
    exact ⟨0, w, u, j0, hh⟩
  · obtain ⟨v, wR, pos, xx, hh⟩ := xread_eff_shape_raw s _ (h1 s)
    exact ⟨1, v, wR, pos, xx, hh⟩
  · obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, hh⟩ := quarter_eff_shape_raw s _ (h2 s)
    exact ⟨2, m, m', e, Qm, wS, α, β, wM, Wm, hh⟩

/-- **For the one world, the effect clause holds on rank four, with meetings read and with meetings held or read.**
For every sem whose instruments 0, 1 and 2 are the one world's clean gadget, x-reading and quarter word, under the
meeting rule of one place and one context, at every s0 whose carriers share a parity: every positive contraction on
Fin 4 is ε-near the joint fragment's effect matrix of some effect, read on the corners. -/
theorem for_the_one_world_the_effect_clause_holds_on_rank_four_with_meetings_read_and_with_meetings_held_or_read
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2) :
    (∀ E : Matrix (Fin 4) (Fin 4) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
      ∃ x : (jointFragment sem oneWorldMeets s0).Ef,
        APFTarget.Near ε (Matrix.of fun k l => jointEffOp x.1 x.2 (corners.symm k) (corners.symm l)) E) ∧
    (∀ E : Matrix (Fin 4) (Fin 4) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
      ∃ x : (jointFragmentH sem oneWorldMeets s0).Ef,
        APFTarget.Near ε (Matrix.of fun k l => jointEffOpH x.1 x.2 (corners.symm k) (corners.symm l)) E) := by
  obtain ⟨hl, hr, hc⟩ := APFOne.JointFarEnd.the_one_worlds_gate_trees sem h0 h1 h2
  have h2E := the_one_worlds_yes_no_trees_come_near_every_positive_contraction sem h0 h1 h2
  exact ⟨fun E hE ε hε => APFSib.JointEffThm.the_effect_clause_on_rank_four_with_meetings_read sem oneWorldMeets
      (fun s : Fin 4 → Sit => par (s 0).2.2 = par (s 1).2.2) hl hr hc h2E s0 hs0 E hE ε hε,
    fun E hE ε hε => APFSib.JointEffThm.the_effect_clause_on_rank_four_with_meetings_held_or_read sem oneWorldMeets
      (fun s : Fin 4 → Sit => par (s 0).2.2 = par (s 1).2.2) hl hr hc h2E s0 hs0 E hE ε hε⟩

end APFSib.OneWorldEffThm

/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_CZ_of_the_two_carriers_and_so_every_unitary_on_the_carriers_beside_one_on_the_register_and_the_stages_map_are_approached_on_the_three_held
title: For the one world, CZ of the two carriers, and so every unitary on the carriers beside one on the
 register, and the stage's map, are approached on the three held
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 12:52 Pacific: "proceed", to this seat's line on piece a of the plan for item 7.
 This pass's Def (czC, heldGates, stageMap) and its row for any two numbers held. Rows 254 and 255. The
 builder's row of pass 307 (every_unitary_on_two_carriers_is_generated, ctrl_conj, Xm_unitary, and his cnot,
 ctrl, gates), his rows 232 (chain_closureS), 233, 236 (czR, steer, ryM, steerGates, steer_in_closure,
 ryM_unitary, kronS_diag_one), 239 and 250 (held3_reg, held3_c0, held3_c1, held3_of_fixed).
status: PROVED. Statements 1 and 2 are of matrices alone. Statements 3 to 5 hold for every sem whose instruments
 0, 1 and 2 are the one world's clean gadget, x-reading and quarter word, with the one world's rule of meeting,
 and every Inv as each asks; statement 6 with the builder's Inv of row 250 and no hypothesis left.
statement: in words. "The gates of the three held" are this pass's heldGates: every unitary on carrier 0, on
 carrier 1 and on the register; CZ of the register with each carrier; and CZ of the two carriers, czC. "The
 stage's map" is this pass's stageMap.
 1. (czOn_zero_one, czC_unitary, kron_diag_one8) CZ of the two carriers as it sits on the three held; it is
    unitary.
 2. (ryM_ct, Xm_from_Z, ctrl_Z_diag, cnot_beside_one_mem, local_beside_one_mem, carriers_gates_beside_one_mem,
    every_unitary_on_the_carriers_beside_one_is_a_product_of_the_gates, steer_mem, the_stages_map_mem) CNOT on
    the carriers is CZ between a quarter-of-π turn of the second carrier and its undoing. So CNOT, every pair
    of one-carrier unitaries, and with the builder's row every unitary on the two carriers, each beside 1 on
    the register, is a product of the gates of the three held. So is every steered turn; and so is the stage's
    map: a unitary on the carriers, then a flip of the register or nothing, then a steered turn.
 3. (for_the_one_world_CZ_of_the_two_carriers_is_approached) For every δ above nought, from every situation
    where Inv holds, a tree in row 232's form δ-near CZ of the two carriers. Inv is asked to say nothing of
    helper 3, to have the carriers at places of one parity, and to be kept when a carrier moves to a place of
    the same parity.
 4. (for_the_one_world_every_product_of_the_gates_of_the_three_held_is_approached) Every product of the gates of
    the three held is unitary and is approached in that form, for every Inv that meets row 254's six hypotheses.
 5. (for_the_one_world_every_unitary_on_the_carriers_beside_one_on_the_register_is_approached) So is every
    unitary on the carriers beside 1 on the register.
 6. (for_the_one_world_under_the_builders_Inv_the_stages_map_is_approached) With the builder's Inv: for every
    unitary Y on the carriers, every corner b of the register and every θ, the stage's map is unitary, and for
    every δ above nought, from every situation where Inv holds, there is a tree in row 232's form δ-near it.
note: The nearness is row 232's: entry by entry, on rank-one inputs, from every start of helper 3. The trees are
 chosen, not built, and nothing bounds their size. Nothing here reads the register or says what the stage's map
 does to a vector. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CZOfTheTwoCarriersOnTheThreeHeldTheGatesOfTheThreeHeldAndTheStagesMap
import Theorems.Thm_APFSib_for_the_one_world_the_round_that_tells_repeated_with_trees_that_undo_its_turns_comes_near_CZ_of_any_two_numbers_held_given_trees_near_the_turns_of_each_on_the_three_held
import Theorems.Thm_APFSib_for_the_one_worlds_sem_and_rule_of_meeting_where_the_register_and_carrier_1_sit_at_carrier_0s_parity_the_CZs_are_approached_and_the_diagonal_pairs_instrument_asks_nothing_of_CZ
import Theorems.Thm_APFOne_every_unitary_on_two_carriers_is_a_finite_product_of_CNOTs_and_one_carrier_unitaries_on_each_carrier

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.OneHelper APFOne.Chain
  APFOne.Split APFOne.SplitThm APFOne.Steer

namespace APFSib.CarrierGatesThm
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.HeldGates

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "kr" => APFTarget.kron

section Matrices

theorem czOn_zero_one : czOn 0 1 = kronS split3 czC 1 := by
  rw [czC, APFOne.SteerThm.kronS_diag_one, czOn]
  congr 1

theorem czC_unitary : czCᴴ * czC = 1 := by
  rw [czC, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  by_cases h : x.1.1 = 1 ∧ x.1.2 = 1 <;> simp [h]

theorem kron_diag_one8 (f : Fin 2 × Fin 2 → ℂ) :
    kr (Matrix.diagonal f) (1 : M2') = Matrix.diagonal fun x : W8 => f x.1 := by
  ext x y
  simp only [APFTarget.kron, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), mul_one]
    · rw [if_neg h2, mul_zero, if_neg (fun h => h2 (congrArg Prod.snd h))]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (congrArg Prod.fst h))]

theorem ryM_ct (φ : ℝ) : (ryM φ)ᴴ =
    !![((Real.cos φ : ℝ) : ℂ), ((Real.sin φ : ℝ) : ℂ); -((Real.sin φ : ℝ) : ℂ), ((Real.cos φ : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryM, Matrix.conjTranspose_apply, Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The exchange is the sign between a quarter-of-π turn and its undoing. -/
theorem Xm_from_Z : APFOne.Universal.Xm =
    ryM (Real.pi / 4) * APFOne.Universal.dg 1 (-1) * (ryM (Real.pi / 4))ᴴ := by
  have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [ryM_ct]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [APFOne.Universal.Xm, APFOne.Universal.dg, ryM, Matrix.mul_apply, Fin.sum_univ_two, hc, hs] <;>
    linear_combination (-1 / 2 : ℂ) * h2

theorem ctrl_Z_diag : APFOne.Universal.ctrl (APFOne.Universal.dg 1 (-1)) =
    Matrix.diagonal fun p : Fin 2 × Fin 2 => if p.1 = 1 ∧ p.2 = 1 then (-1 : ℂ) else 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [APFOne.Universal.ctrl, APFTarget.kron, APFOne.Universal.P0, APFOne.Universal.P1,
      APFOne.Universal.dg]

theorem cnot_beside_one_mem : kr APFOne.Universal.cnot (1 : M2') ∈ Submonoid.closure heldGates := by
  have hR : (ryM (Real.pi / 4))ᴴ * ryM (Real.pi / 4) = 1 := APFOne.SteerThm.ryM_unitary _
  have hR' : ryM (Real.pi / 4) * (ryM (Real.pi / 4))ᴴ = 1 := mul_eq_one_comm.mp hR
  have e : APFOne.Universal.cnot = kr (1 : M2') (ryM (Real.pi / 4)) *
      (Matrix.diagonal fun p : Fin 2 × Fin 2 => if p.1 = 1 ∧ p.2 = 1 then (-1 : ℂ) else 1) *
      kr (1 : M2') (ryM (Real.pi / 4))ᴴ := by
    rw [← ctrl_Z_diag, APFOne.UniversalThm.ctrl_conj _ _ hR', ← Xm_from_Z]
    rfl
  have hcz : kr (Matrix.diagonal fun p : Fin 2 × Fin 2 => if p.1 = 1 ∧ p.2 = 1 then (-1 : ℂ) else 1)
      (1 : M2') = czC := by rw [czC, kron_diag_one8]
  have e8 : kr APFOne.Universal.cnot (1 : M2') =
      kr (kr (1 : M2') (ryM (Real.pi / 4))) (1 : M2') * czC *
        kr (kr (1 : M2') (ryM (Real.pi / 4))ᴴ) (1 : M2') := by
    rw [e, ← hcz, APFSib.ResWorldThm.kron_mulG, APFSib.ResWorldThm.kron_mulG, Matrix.one_mul, Matrix.one_mul]
  rw [e8]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inr (Or.inl ⟨_, hR, rfl⟩)))
      (Submonoid.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (Submonoid.subset_closure (Or.inr (Or.inl ⟨_, by
      rw [Matrix.conjTranspose_conjTranspose]
      exact hR', rfl⟩)))

theorem local_beside_one_mem (Am Bm : M2') (hA : Amᴴ * Am = 1) (hB : Bmᴴ * Bm = 1) :
    kr (kr Am Bm) (1 : M2') ∈ Submonoid.closure heldGates := by
  have e : kr (kr Am Bm) (1 : M2') = kr (kr Am (1 : M2')) (1 : M2') * kr (kr (1 : M2') Bm) (1 : M2') := by
    simp only [APFSib.ResWorldThm.kron_mulG, Matrix.mul_one, Matrix.one_mul]
  rw [e]
  exact Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl ⟨Am, hA, rfl⟩))
    (Submonoid.subset_closure (Or.inr (Or.inl ⟨Bm, hB, rfl⟩)))

theorem carriers_gates_beside_one_mem (Y : M4) (hY : Y ∈ Submonoid.closure APFOne.Universal.gates) :
    kr Y (1 : M2') ∈ Submonoid.closure heldGates := by
  induction hY using Submonoid.closure_induction with
  | mem g hg =>
    rcases hg with rfl | ⟨Am, Bm, hA, hB, rfl⟩
    · exact cnot_beside_one_mem
    · exact local_beside_one_mem Am Bm hA hB
  | one =>
    rw [APFSib.ResWorldThm.kron_one_oneG]
    exact Submonoid.one_mem _
  | mul a b _ _ ha hb =>
    have e : kr (a * b) (1 : M2') = kr a (1 : M2') * kr b (1 : M2') := by
      rw [APFSib.ResWorldThm.kron_mulG, Matrix.one_mul]
    rw [e]
    exact Submonoid.mul_mem _ ha hb

/-- **Every unitary on the carriers, beside 1 on the register, is a product of the gates of the three held.** -/
theorem every_unitary_on_the_carriers_beside_one_is_a_product_of_the_gates (Y : M4) (hY : Yᴴ * Y = 1) :
    kr Y (1 : M2') ∈ Submonoid.closure heldGates :=
  carriers_gates_beside_one_mem Y (APFOne.UniversalThm.every_unitary_on_two_carriers_is_generated Y hY)

theorem steer_mem (θ : Fin 2 × Fin 2 → ℝ) : steer θ ∈ Submonoid.closure heldGates :=
  Submonoid.closure_mono (fun g hg => by
    rcases hg with rfl | rfl | ⟨φ, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inl ⟨ryM φ, APFOne.SteerThm.ryM_unitary φ, rfl⟩)))
    (APFOne.SteerThm.steer_in_closure θ)

/-- **The stage's map is a product of the gates of the three held.** -/
theorem the_stages_map_mem (θ : Fin 2 × Fin 2 → ℝ) (b : Fin 2) (Y : M4) (hY : Yᴴ * Y = 1) :
    stageMap θ b Y ∈ Submonoid.closure heldGates := by
  rw [stageMap]
  have hflip : (if b = 0 then (1 : M2') else APFOne.Universal.Xm)ᴴ *
      (if b = 0 then (1 : M2') else APFOne.Universal.Xm) = 1 := by
    by_cases hb : b = 0
    · rw [if_pos hb, Matrix.conjTranspose_one, Matrix.one_mul]
    · rw [if_neg hb]
      exact APFOne.UniversalThm.Xm_unitary
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (steer_mem θ) (Submonoid.subset_closure (Or.inr (Or.inr (Or.inl ⟨_, hflip, rfl⟩)))))
    (every_unitary_on_the_carriers_beside_one_is_a_product_of_the_gates Y hY)

end Matrices

section TheOneWorld

/-- **For the one world, CZ of the two carriers is approached,** in row 232's form. -/
theorem for_the_one_world_CZ_of_the_two_carriers_is_approached (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (Inv : (Fin 4 → Sit) → Prop) (hPar : ∀ s, Inv s → par (s 1).2.2 = par (s 0).2.2)
    (hInv3 : ∀ s e : Fin 4 → Sit, Inv s → (∀ j, j ≠ 3 → e j = s j) → Inv e)
    (hInv0 : ∀ (s : Fin 4 → Sit) (y : Sit), par y.2.2 = par (s 0).2.2 → Inv s → Inv (Function.update s 0 y))
    (hInv1 : ∀ (s : Fin 4 → Sit) (y : Sit), par y.2.2 = par (s 1).2.2 → Inv s → Inv (Function.update s 1 y)) :
    ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t czC := by
  intro δ hδ s hs
  have hTreeC := fun (V : M2') (hV : Vᴴ * V = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → Sit) (hs : Inv s) =>
    APFOne.CarrierThm.for_the_one_world_every_turn_of_a_carrier_is_approached_on_the_three_held sem h0 h2
      oneWorldMeets Inv hInv0 hInv1 V hV δ hδ s hs
  exact APFSib.NearCZTwoThm.the_repeated_round_with_its_turns_undone_is_near_CZ_of_two_numbers_held sem h1 h2
    0 (by decide) (fun x => x.1.1) (fun _ => rfl) (fun Km => kr (kr Km (1 : M2')) (1 : M2'))
    APFOne.CarrierThm.onWay4_zero_split (fun V hV => APFOne.CarrierThm.kron_c0_unitary V hV)
    (fun Am Bm => by simp only [APFSib.ResWorldThm.kron_mulG, Matrix.one_mul])
    (by simp only [APFSib.ResWorldThm.kron_one_oneG])
    1 (by decide) (fun x => x.1.2) (fun _ => rfl) (fun Km => kr (kr (1 : M2') Km) (1 : M2'))
    APFOne.CarrierThm.onWay4_one_split (fun V hV => APFOne.CarrierThm.kron_c1_unitary V hV)
    (fun Am Bm => by simp only [APFSib.ResWorldThm.kron_mulG, Matrix.one_mul])
    (by simp only [APFSib.ResWorldThm.kron_one_oneG])
    czC czOn_zero_one czC_unitary Inv hPar hInv3
    (fun V hV δ hδ s hs => (hTreeC V hV δ hδ s hs).1) (fun V hV δ hδ s hs => (hTreeC V hV δ hδ s hs).2)
    δ hδ s hs

/-- **For the one world, every product of the gates of the three held is approached.** -/
theorem for_the_one_world_every_product_of_the_gates_of_the_three_held_is_approached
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
    ∀ Q ∈ Submonoid.closure heldGates, Qᴴ * Q = 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t Q := by
  have hc : ∀ (s' : Fin 4 → Sit) b, ∑ j, ((jsem4 sem oneWorldMeets s' b).K j)ᴴ *
      (jsem4 sem oneWorldMeets s' b).K j = 1 :=
    fun s' b => APFSib.ResWorldThm.jsem4_complete sem oneWorldMeets s' b
  have hTreeC := fun (V : M2') (hV : Vᴴ * V = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → Sit) (hs : Inv s) =>
    APFOne.CarrierThm.for_the_one_world_every_turn_of_a_carrier_is_approached_on_the_three_held sem h0 h2
      oneWorldMeets Inv hInv0 hInv1 V hV δ hδ s hs
  have hczR := APFSib.NearCZThm.for_the_one_world_CZ_of_the_register_with_each_carrier_is_approached sem h0 h1
    h2 Inv hPar0 hPar1 hInv3 hInv0 hInv1 hInv2
  have hczC := for_the_one_world_CZ_of_the_two_carriers_is_approached sem h0 h1 h2 Inv
    (fun s h => (hPar1 s h).symm.trans (hPar0 s h)) hInv3 hInv0 hInv1
  refine chain_closureS split3 hc Inv heldGates (fun g hg => ?_)
  rcases hg with ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩ | rfl | rfl | rfl
  · exact ⟨APFOne.CarrierThm.kron_c0_unitary V hV, fun δ hδ s hs => (hTreeC V hV δ hδ s hs).1⟩
  · exact ⟨APFOne.CarrierThm.kron_c1_unitary V hV, fun δ hδ s hs => (hTreeC V hV δ hδ s hs).2⟩
  · exact ⟨APFOne.RegisterThm.kron_reg_unitary V hV, fun δ hδ s hs =>
      APFOne.RegisterThm.for_the_one_world_every_turn_of_the_register_is_approached sem h0 h2 oneWorldMeets Inv
        hInv2 V hV δ hδ s hs⟩
  · exact ⟨APFOne.SteerThm.czR_unitary 0, fun δ hδ s hs => hczR 0 δ hδ s hs⟩
  · exact ⟨APFOne.SteerThm.czR_unitary 1, fun δ hδ s hs => hczR 1 δ hδ s hs⟩
  · exact ⟨czC_unitary, fun δ hδ s hs => hczC δ hδ s hs⟩

/-- **For the one world, every unitary on the carriers beside 1 on the register is approached.** -/
theorem for_the_one_world_every_unitary_on_the_carriers_beside_one_on_the_register_is_approached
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
    (hInv2 : ∀ (s : Fin 4 → Sit) (y : Sit), par y.2.2 = par (s 2).2.2 → Inv s → Inv (Function.update s 2 y))
    (Y : M4) (hY : Yᴴ * Y = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → Sit) (hs : Inv s) :
    ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
      ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (kr Y (1 : M2')) :=
  (for_the_one_world_every_product_of_the_gates_of_the_three_held_is_approached sem h0 h1 h2 Inv hPar0 hPar1
    hInv3 hInv0 hInv1 hInv2 _ (every_unitary_on_the_carriers_beside_one_is_a_product_of_the_gates Y hY)).2
    δ hδ s hs

/-- **For the one world, under the builder's Inv, the stage's map is approached.** -/
theorem for_the_one_world_under_the_builders_Inv_the_stages_map_is_approached
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (θ : Fin 2 × Fin 2 → ℝ) (b : Fin 2) (Y : M4) (hY : Yᴴ * Y = 1) :
    (stageMap θ b Y)ᴴ * stageMap θ b Y = 1 ∧
      ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit,
        par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2 →
        ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s,
          ProductLeavesS split3 t ∧
          EndsIn (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) t ∧
          NearS split3 δ t (stageMap θ b Y) :=
  for_the_one_world_every_product_of_the_gates_of_the_three_held_is_approached sem h0 h1 h2
    (fun e => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2)
    (fun _ h => h.2) (fun _ h => h.2.trans h.1.symm)
    (fun s e h he => APFOne.HeldParityThm.held3_of_fixed s e he h)
    (fun s y hy h => APFOne.HeldParityThm.held3_c0 s y hy h)
    (fun s y hy h => APFOne.HeldParityThm.held3_c1 s y hy h)
    (fun s y hy h => APFOne.HeldParityThm.held3_reg s y hy h)
    _ (the_stages_map_mem θ b Y hY)

end TheOneWorld

end APFSib.CarrierGatesThm

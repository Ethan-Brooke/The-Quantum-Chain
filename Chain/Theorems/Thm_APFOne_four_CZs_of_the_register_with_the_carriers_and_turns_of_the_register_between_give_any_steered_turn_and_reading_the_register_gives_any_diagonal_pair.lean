/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 326, 2026-12-01; not gated, not reviewed)
name: APFOne_four_CZs_of_the_register_with_the_carriers_and_turns_of_the_register_between_give_any_steered_turn_and_reading_the_register_gives_any_diagonal_pair
title: Four CZs of the register with the carriers, and turns of the register between, give any steered turn; and
 reading the register gives any diagonal pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 08:53 and 08:58 Pacific: "Proceed". Sib's scoping NOTE of
 2026-11-30 21:11, section 3 and item 6 (the steered turn from four gates, and the instrument after the register is
 read); its gate.py, which checks the four-gate circuit numerically. This pass's Def. Row 232 (pass 324:
 kronS, chanS, ProductLeavesS, NearS, split3, the_three_held_and_one_helper) and row 233 (pass 325:
 onWay4_two_split, kron_reg_unitary, for_the_one_world_every_turn_of_the_register_is_approached). Sib's czOn (row
 220) and jsem4_complete.
status: PROVED, from the files named; the last theorem is conditional on trees near the two CZs, named in its
 statement.
statement: in words. W8 is the three held: the carriers' corner p and the register's side.
 1. (blk_mul, regTurn_blk, czR_blk) Maps that act on the register corner by corner multiply corner by corner; a turn
    of the register and each CZ of the register with a carrier are such maps.
 2. (ry_add, z_ry, z_sq, ry_add', corner_identity) Turns add; the sign Z turns a turn back; at each corner the
    circuit's product is the turn by steerAngle.
 3. (steer_circuit, steer_any) The circuit with angles α, β, γ, δ is the steered turn by δ ± α ± γ ± β at each
    corner; with angA θ, angB θ, angG θ, angD θ it is the steered turn by θ, for any four angles θ.
 4. (ryM_unitary, czR_unitary, regTurn_unitary, steerGates_unitary, steer_unitary, steer_in_closure) The gates and
    the steered turn are unitary, and every steered turn is in the monoid the gates generate.
 5. (read_steer, read_complete) The register set to its first side, the steered turn, and the register read at
    side r leave the carriers the diagonal of cos θ (r first) or of sin θ (r second); the two square-sum to one.
 6. (any_pair, the_instrument_with_any_diagonal_pair) For any real diagonals d0 and d1, d1 not negative, with
    d0² + d1² = 1 at each corner, some steered turn leaves d0 on one answer and d1 on the other.
 7. (kronS_diag_one, czOn_zero_two, czOn_one_two, regTurn_split) On the four numbers, CZ of numbers 0 and 2, CZ of
    numbers 1 and 2, and a turn on number 2 are those gates on the three held beside 1 on helper 3.
 8. (for_the_one_world_given_the_register_carrier_CZs_every_steered_turn_is_approached) For every sem whose
    instruments 0 and 2 are the one world's clean gadget and quarter word, every rule of meeting and every Inv kept
    when the register moves to a place of the same parity: given trees near each of the two CZs from every
    situation where Inv holds, with leaves on the three held beside helper 3 ending where Inv holds, every steered
    turn has such a tree from every such situation whose channel on the three held is ε-near it on every ρ from
    every start of helper 3.
note: It is item 6's first half of Sib's scoping table, with the instrument's algebra. The trees near the two CZs
 are items 2 and 3 (Sib's). That the instrument's branch effects, read through the trees, come near the diagonal
 pair is item 6's second half, not here. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheSteeredTurnOfTheRegisterItsGatesCZOfTheRegisterWithEachCarrierAndTurnsOfTheRegisterItsBlocksAndTheRegisterPreparedAndRead
import Definitions.Def_APFSib_CZOnTwoOfTheFourNumbersTheOtherTwoLeftAsTheyWere
import Theorems.Thm_APFOne_trees_of_the_gadget_and_quarter_word_lifted_to_the_register_come_near_its_every_turn_from_every_start_of_helper_3_with_leaves_on_the_three_held_beside_helper_3

set_option autoImplicit false

open Matrix APFOne.Split APFOne.Steer APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.Fragment
  APFOne.Chain APFSib.OneHelper

namespace APFOne.SteerThm

theorem blk_mul (f g : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : blk f * blk g = blk fun p => f p * g p := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, blk]

theorem regTurn_blk (φ : ℝ) : regTurn φ = blk fun _ => ryM φ := by
  ext ⟨p, c⟩ ⟨q, d⟩
  simp only [regTurn, blk, APFTarget.kron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p = q <;> simp [h]

theorem czR_blk (i : Fin 2) : czR i = blk fun p =>
    Matrix.diagonal fun c => if (if i = 0 then p.1 else p.2) = 1 ∧ c = 1 then -1 else 1 := by
  ext ⟨p, c⟩ ⟨q, d⟩
  simp only [czR, blk, carrierSide, Matrix.diagonal_apply, Matrix.of_apply, Prod.mk.injEq]
  by_cases h : p = q
  · subst h; by_cases hc : c = d <;> simp [hc]
  · simp [h]

theorem ry_add (a b : ℝ) : ryM a * ryM b = ryM (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryM, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.cos_add, Complex.sin_add] <;> ring

theorem z_ry (a : ℝ) : (Matrix.diagonal fun c : Fin 2 => if c = 1 then (-1 : ℂ) else 1) * ryM a =
    ryM (-a) * Matrix.diagonal fun c : Fin 2 => if c = 1 then (-1 : ℂ) else 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryM, Matrix.mul_apply, Fin.sum_univ_two]

theorem z_sq : (Matrix.diagonal fun c : Fin 2 => if c = 1 then (-1 : ℂ) else 1) *
    (Matrix.diagonal fun c : Fin 2 => if c = 1 then (-1 : ℂ) else 1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext c
  fin_cases c <;> simp

theorem ry_add' (a b : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) : ryM a * (ryM b * X) = ryM (a + b) * X := by
  rw [← Matrix.mul_assoc, ry_add]

theorem corner_identity (α β γ δ : ℝ) (p : Fin 2 × Fin 2) :
    (Matrix.diagonal fun c : Fin 2 => if p.1 = 1 ∧ c = 1 then (-1 : ℂ) else 1) * ryM α *
      (Matrix.diagonal fun c : Fin 2 => if p.2 = 1 ∧ c = 1 then (-1 : ℂ) else 1) * ryM β *
      (Matrix.diagonal fun c : Fin 2 => if p.1 = 1 ∧ c = 1 then (-1 : ℂ) else 1) * ryM γ *
      (Matrix.diagonal fun c : Fin 2 => if p.2 = 1 ∧ c = 1 then (-1 : ℂ) else 1) * ryM δ =
    ryM (steerAngle α β γ δ p) := by
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, true_and, zero_ne_one, false_and, if_false,
      Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, z_ry, z_sq, ry_add, ry_add'] <;>
    congr 1 <;> simp [steerAngle, sg] <;> ring

theorem steer_circuit (α β γ δ : ℝ) : steerCirc α β γ δ = steer (steerAngle α β γ δ) := by
  unfold steerCirc steer
  simp only [czR_blk, regTurn_blk, blk_mul]
  congr 1
  funext p
  simpa using corner_identity α β γ δ p

theorem steer_any (θ : Fin 2 × Fin 2 → ℝ) : steerCirc (angA θ) (angB θ) (angG θ) (angD θ) = steer θ := by
  rw [steer_circuit]
  congr 1
  funext p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [steerAngle, sg, angA, angB, angG, angD] <;> ring

theorem ryM_unitary (φ : ℝ) : (ryM φ)ᴴ * ryM φ = 1 := by
  have h : ((Real.cos φ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * ((Real.sin φ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one]
    congr 1
    nlinarith [Real.cos_sq_add_sin_sq φ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;> first | linear_combination h | ring

theorem czR_unitary (i : Fin 2) : (czR i)ᴴ * czR i = 1 := by
  rw [czR, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  by_cases h : carrierSide i x = 1 ∧ x.2 = 1 <;> simp [h]

theorem regTurn_unitary (φ : ℝ) : (regTurn φ)ᴴ * regTurn φ = 1 :=
  APFOne.RegisterThm.kron_reg_unitary (ryM φ) (ryM_unitary φ)

theorem steerGates_unitary (g : Matrix W8 W8 ℂ) (hg : g ∈ steerGates) : gᴴ * g = 1 := by
  rcases hg with rfl | rfl | ⟨φ, rfl⟩
  · exact czR_unitary 0
  · exact czR_unitary 1
  · exact regTurn_unitary φ

theorem steer_in_closure (θ : Fin 2 × Fin 2 → ℝ) : steer θ ∈ Submonoid.closure steerGates := by
  rw [← steer_any]
  unfold steerCirc
  have h0 : czR 0 ∈ Submonoid.closure steerGates := Submonoid.subset_closure (Or.inl rfl)
  have h1 : czR 1 ∈ Submonoid.closure steerGates := Submonoid.subset_closure (Or.inr (Or.inl rfl))
  have hr : ∀ φ : ℝ, regTurn φ ∈ Submonoid.closure steerGates :=
    fun φ => Submonoid.subset_closure (Or.inr (Or.inr ⟨φ, rfl⟩))
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ h0 (hr _)) h1) (hr _)) h0) (hr _)) h1) (hr _)

theorem steer_unitary (θ : Fin 2 × Fin 2 → ℝ) : (steer θ)ᴴ * steer θ = 1 := by
  rw [← steer_any]
  unfold steerCirc
  have hu : ∀ g : Matrix W8 W8 ℂ, g ∈ steerGates → gᴴ * g = 1 := steerGates_unitary
  have hmul : ∀ x y : Matrix W8 W8 ℂ, xᴴ * x = 1 → yᴴ * y = 1 → (x * y)ᴴ * (x * y) = 1 := by
    intro x y hx hy
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hx, Matrix.one_mul, hy]
  refine hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (czR_unitary 0) (regTurn_unitary _))
    (czR_unitary 1)) (regTurn_unitary _)) (czR_unitary 0)) (regTurn_unitary _)) (czR_unitary 1)) (regTurn_unitary _)

theorem read_steer (θ : Fin 2 × Fin 2 → ℝ) (r : Fin 2) :
    readReg r * steer θ * prepReg =
      Matrix.diagonal fun p => if r = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases r <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, readReg, steer, blk, prepReg, Fintype.sum_prod_type,
      Fin.sum_univ_two, ryM, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem read_complete (θ : Fin 2 × Fin 2 → ℝ) :
    ∑ r : Fin 2, (readReg r * steer θ * prepReg)ᴴ * (readReg r * steer θ * prepReg) = 1 := by
  rw [Fin.sum_univ_two, read_steer, read_steer]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext p
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one]
  congr 1
  nlinarith [Real.cos_sq_add_sin_sq (θ p)]

theorem any_pair (d0 d1 : Fin 2 × Fin 2 → ℝ) (h : ∀ p, 0 ≤ d1 p ∧ d0 p ^ 2 + d1 p ^ 2 = 1) :
    ∃ θ : Fin 2 × Fin 2 → ℝ, ∀ p, Real.cos (θ p) = d0 p ∧ Real.sin (θ p) = d1 p := by
  refine ⟨fun p => Real.arccos (d0 p), fun p => ?_⟩
  obtain ⟨h1, h2⟩ := h p
  have hb : d0 p ^ 2 ≤ 1 := by nlinarith [sq_nonneg (d1 p)]
  have hlo : -1 ≤ d0 p := by nlinarith [sq_nonneg (d0 p + 1)]
  have hhi : d0 p ≤ 1 := by nlinarith [sq_nonneg (d0 p - 1)]
  refine ⟨Real.cos_arccos hlo hhi, ?_⟩
  rw [Real.sin_arccos, show 1 - d0 p ^ 2 = d1 p ^ 2 by linarith, Real.sqrt_sq h1]

/-- **The instrument with any diagonal pair.** For any two real diagonals with nonnegative second entries whose
squares sum to one at each corner, a steered turn whose register, set to its first side and read, leaves the
carriers the first diagonal on one answer and the second on the other. -/
theorem the_instrument_with_any_diagonal_pair (d0 d1 : Fin 2 × Fin 2 → ℝ)
    (h : ∀ p, 0 ≤ d1 p ∧ d0 p ^ 2 + d1 p ^ 2 = 1) :
    ∃ θ : Fin 2 × Fin 2 → ℝ,
      readReg 0 * steer θ * prepReg = Matrix.diagonal (fun p => ((d0 p : ℝ) : ℂ)) ∧
      readReg 1 * steer θ * prepReg = Matrix.diagonal (fun p => ((d1 p : ℝ) : ℂ)) := by
  obtain ⟨θ, hθ⟩ := any_pair d0 d1 h
  refine ⟨θ, ?_, ?_⟩
  · rw [read_steer]
    congr 1
    funext p
    simp [(hθ p).1]
  · rw [read_steer]
    congr 1
    funext p
    simp [(hθ p).2]

theorem kronS_diag_one {X Y : Type} [DecidableEq X] [DecidableEq Y] (σ : W4 ≃ X × Y) (f : X → ℂ) :
    kronS σ (Matrix.diagonal f) (1 : Matrix Y Y ℂ) = Matrix.diagonal fun w => f (σ w).1 := by
  ext p q
  simp only [kronS, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · have h' : σ p ≠ σ q := fun e => h (σ.injective e)
    by_cases h1 : (σ p).1 = (σ q).1
    · have h2 : (σ p).2 ≠ (σ q).2 := fun e => h' (Prod.ext h1 e)
      simp [h, h2]
    · simp [h, h1]

theorem czOn_zero_two : czOn 0 2 = kronS split3 (czR 0) 1 := by
  rw [czR, kronS_diag_one, czOn]
  congr 1

theorem czOn_one_two : czOn 1 2 = kronS split3 (czR 1) 1 := by
  rw [czR, kronS_diag_one, czOn]
  congr 1

theorem regTurn_split (φ : ℝ) : onWay4 2 (ryM φ) = kronS split3 (regTurn φ) 1 :=
  APFOne.RegisterThm.onWay4_two_split (ryM φ)

section TheOneWorld

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- **The steered turn is approached, given the two CZs.** For every sem whose instruments 0 and 2 are the one world's
clean gadget and quarter word, every rule of meeting, and every Inv kept when the register moves to a place of the
same parity: given trees near CZ of the register with each carrier from every situation where Inv holds, with leaves
on the three held beside helper 3 ending where Inv holds, every steered turn has, from every such situation, a tree
with such leaves ending where Inv holds whose channel on the three held is ε-near it on every ρ from every start of
helper 3. -/
theorem for_the_one_world_given_the_register_carrier_CZs_every_steered_turn_is_approached
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (Inv : (Fin 4 → Sit) → Prop)
    (hInv : ∀ (s : Fin 4 → Sit) (y : Sit), APFOne.Parity.par y.2.2 = APFOne.Parity.par (s 2).2.2 → Inv s →
      Inv (Function.update s 2 y))
    (hcz : ∀ i : Fin 2, ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (czR i))
    (θ : Fin 2 × Fin 2 → ℝ) (ε : ℝ) (hε : 0 < ε) (s : Fin 4 → Sit) (hs : Inv s) :
    ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s, ProductLeavesS split3 t ∧ EndsIn Inv t ∧
      ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ) (i i' : W8),
        ‖(chanS split3 t w ρ - ((wtF w : ℝ) : ℂ) • (steer θ * ρ * (steer θ)ᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
          ε * wtF w * ∑ a, ∑ b, ‖ρ a b‖ :=
  APFOne.SplitThm.the_three_held_and_one_helper (fun s b => APFSib.ResWorldThm.jsem4_complete sem meets s b) Inv
    steerGates
    (fun g hg => ⟨steerGates_unitary g hg, fun δ hδ s hs => by
      rcases hg with rfl | rfl | ⟨φ, rfl⟩
      · exact hcz 0 δ hδ s hs
      · exact hcz 1 δ hδ s hs
      · exact APFOne.RegisterThm.for_the_one_world_every_turn_of_the_register_is_approached sem h0 h2 meets Inv
          hInv (ryM φ) (ryM_unitary φ) δ hδ s hs⟩)
    (steer θ) (steer_in_closure θ) ε hε s hs

end TheOneWorld

end APFOne.SteerThm

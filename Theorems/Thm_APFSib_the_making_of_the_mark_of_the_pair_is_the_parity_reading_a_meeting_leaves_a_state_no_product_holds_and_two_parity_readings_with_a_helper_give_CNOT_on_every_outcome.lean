/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_making_of_the_mark_of_the_pair_is_the_parity_reading_a_meeting_leaves_a_state_no_product_holds_and_two_parity_readings_with_a_helper_give_CNOT_on_every_outcome
title: The making of the mark of the pair is the parity reading; a meeting of two carriers leaves a state that no
 product holds; and two parity readings with a helper give CNOT on every outcome
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 08:00 Pacific: "Yes, and yes, this is awesome" (RULING of 08:01: ways of
 different pairs that meet make the mark of the pair; each way's instruments may take any free way as their partner).
 This seat's NOTE of 07:54 (when two pairs meet, on paper), whose items (a) to (c) this file types. The world's
 making of the mark of the pair (gainPair, Def_APFPaper6_TheMarkOfThePair) and the joint as four complex numbers
 (toC, Def_APFSib_TheJointAtAPlaceAsFourComplexNumbers...). The builder's MSG_278, which agrees the split.
status: PROVED, from the files named; no hypothesis.
statement: in words.
 1. (gainPair_true_corners, gainPair_false_corners) Read on the joint's four corners, the making of the mark of the
    pair with both ways on the same side keeps the corners where the two sides agree and sets the others to nought;
    with the ways on opposite sides it keeps the others. That is the parity reading, by the two projectors.
 2. (bell_step) Its two branches, the second followed by a flip of the second carrier, make a two-branch instrument
    whose squares sum to one, and on the state with every corner one both branches leave the state with one at the
    agreeing corners and nought at the others.
 3. (bell_not_product) That state is no product of a state of each carrier.
 4. (cnot_from_two_parity_readings_and_a_helper) With a helper of both sides between two carriers, a Z⊗Z reading of
    the first carrier and the helper, an X⊗X reading of the helper and the second carrier, and a reading of the
    helper's sides, followed by Z on the first carrier and X on the second as the records say, act on the two
    carriers as twice CNOT, up to a sign, on every one of the eight outcomes. The readings are written unscaled.
note: The X⊗X reading is the parity reading after a turn of the helper and the second carrier to the second basis;
 that the world reaches those turns as near as one likes is row 173's, not typed here for this case. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs

set_option autoImplicit false

open Matrix

namespace APFSib.Meeting

/-- The making of the mark of the pair, with both ways on the same side, keeps the corners where the two sides agree. -/
theorem gainPair_true_corners (J : APFPaper6.TwoWays.Joint2) :
    APFSib.Place.toC (APFPaper6.TwoWaysGrid.gainPair true J) =
      Matrix.diagonal (fun c : Fin 2 × Fin 2 => if c.1 = c.2 then (1 : ℂ) else 0) *ᵥ APFSib.Place.toC J := by
  funext c
  rw [Matrix.mulVec_diagonal]
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;>
    simp [APFPaper6.TwoWaysGrid.gainPair, APFSib.Place.toC, APFSib.Place.cpart, Complex.ext_iff]

theorem gainPair_false_corners (J : APFPaper6.TwoWays.Joint2) :
    APFSib.Place.toC (APFPaper6.TwoWaysGrid.gainPair false J) =
      Matrix.diagonal (fun c : Fin 2 × Fin 2 => if c.1 = c.2 then (0 : ℂ) else 1) *ᵥ APFSib.Place.toC J := by
  funext c
  rw [Matrix.mulVec_diagonal]
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;>
    simp [APFPaper6.TwoWaysGrid.gainPair, APFSib.Place.toC, APFSib.Place.cpart, Complex.ext_iff]

/-- A flip of the second carrier's sides, beside the first carrier's identity. -/
theorem bell_step :
    let Ps : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal fun c => if c.1 = c.2 then 1 else 0
    let Po : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal fun c => if c.1 = c.2 then 0 else 1
    let Kp := Ps
    let Km := APFTarget.kron (1 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 1, 0] * Po
    (Kpᴴ * Kp + Kmᴴ * Km = 1) ∧
    (Kp *ᵥ (fun _ => (1 : ℂ)) = fun c => if c.1 = c.2 then 1 else 0) ∧
    (Km *ᵥ (fun _ => (1 : ℂ)) = fun c => if c.1 = c.2 then 1 else 0) := by
  intro Ps Po Kp Km
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Kp, Km, Ps, Po, Matrix.mul_apply, Fintype.sum_prod_type, APFTarget.kron, Matrix.diagonal,
        Matrix.conjTranspose_apply, Matrix.one_apply]
  · funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Kp, Ps, Matrix.mulVec, dotProduct, Matrix.diagonal]
  · funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Km, Po, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, APFTarget.kron,
        Matrix.diagonal, Matrix.one_apply]

/-- The state both branches leave is not a product of the two carriers' states. -/
theorem bell_not_product :
    ¬ ∃ u v : Fin 2 → ℂ, ∀ c : Fin 2 × Fin 2, (if c.1 = c.2 then (1 : ℂ) else 0) = u c.1 * v c.2 := by
  rintro ⟨u, v, h⟩
  have h00 := h (0, 0)
  have h11 := h (1, 1)
  have h01 := h (0, 1)
  simp at h00 h11 h01
  rcases h01 with h0 | h0
  · rw [h0, zero_mul] at h00; exact one_ne_zero h00
  · rw [h0, mul_zero] at h11; exact one_ne_zero h11

set_option maxHeartbeats 4000000 in
/-- CNOT from two parity readings and a helper. The helper, of three corners in order (carrier c, helper a, carrier t),
starts at both of its sides (|+⟩ unscaled). A Z⊗Z reading of c and a with record b₁, an X⊗X reading of a and t with
record b₂, and a reading of a's sides with record m₃, followed by Z on c when b₂ is the minus record and X on t when
b₁ and m₃ disagree, act on the two carriers as twice CNOT, up to a sign, on every one of the eight outcomes. The readings are
written unscaled: 1 ± Z⊗Z and 1 ± X⊗X, each twice its projector. -/
theorem cnot_from_two_parity_readings_and_a_helper (b1 b2 : Bool) (m3 : Fin 2) :
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let ZZ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := APFTarget.kron (APFTarget.kron Z Z) 1
    let XX : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := APFTarget.kron (APFTarget.kron 1 X) X
    let P1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := 1 + (if b1 then (1 : ℂ) else -1) • ZZ
    let P2 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := 1 + (if b2 then (1 : ℂ) else -1) • XX
    let E : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun x y => if x.1.1 = y.1 ∧ x.2 = y.2 then 1 else 0
    let R : Matrix (Fin 2 × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
      Matrix.of fun y x => if x.1.1 = y.1 ∧ x.2 = y.2 ∧ x.1.2 = m3 then 1 else 0
    let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      APFTarget.kron (if b2 then 1 else Z) (if b1 = decide (m3 = 0) then 1 else X)
    let CN : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun y y' => if y.1 = y'.1 ∧ (y.2 = y'.2 ↔ y'.1 = 0) then 1 else 0
    C * (R * P2 * P1 * E) = (if b2 = false ∧ b1 ≠ decide (m3 = 0) then (-2 : ℂ) else 2) • CN := by
  intro Z X ZZ XX P1 P2 E R C CN
  cases b1 <;> cases b2 <;> fin_cases m3 <;>
  · ext ⟨c, t⟩ ⟨c', t'⟩
    fin_cases c <;> fin_cases t <;> fin_cases c' <;> fin_cases t' <;>
      simp [Z, X, ZZ, XX, P1, P2, E, R, C, CN, Matrix.mul_apply, Fintype.sum_prod_type, APFTarget.kron,
        Matrix.one_apply, Matrix.add_apply] <;> norm_num

end APFSib.Meeting

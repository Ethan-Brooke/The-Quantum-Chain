/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed; first built beside the tree, carried into it by pass 365 with only its imports and this line changed)
name: APFPaper10_two_first_jets_side_by_side_are_K3s_carrier_of_two_held_components_and_Paper_10s_quarter_turn_is_its_common_quarter_turn
title: Two of Paper 10's first jets side by side are K3's carrier of two held components, and Paper 10's quarter turn on each is the carrier's common quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 09:28 Pacific: "Yes", to building Paper 10 beside
 the tree and typing the Paper 10 to K3 bridge (step 2 of 09:16), with "nothing more at one mark" folded in.
 A direction; not a ruling. Paper 10's Prove2Me files, read from the author's computer at
 __APF Library/Prove2Me/Paper10 on 4 December: Definitions/Def_APFPaper10_FirstJetGeometry.lean (firstJet,
 Curve, jetSetoid, linearReading, quarterTurn) and FirstJetGeometryProofs.lean (Paper 10 XV, "First Jets and
 the Minimum Two-Dimensional Linear Carrier": first_jet_quotient_realization, rank_one_reading_has_kernel,
 minimum_complete_first_order_carrier). Both built here unchanged, at this tree's pinned Mathlib, beside the
 tree as modules Definitions.Def_APFPaper10_FirstJetGeometry and Paper10.FirstJetGeometryProofs. K3:
 Def_APFPaper5_K3_CarrierFrame and Thm_APFPaper5_K3_carrier_representation (13 November). Sib's MAP of 2
 December lists this bridge as not typed.
status: Theorems on every space V of held states that meets IsTwoComponentCarrier B J a b, and on four real
 coordinates. The bridge is a reading of K3's two components as Paper 10's first jets: value and rate. That an
 interface meets the checklist is NOT shown: that is the carrier gap. Nothing is derived from the six inputs.
statement: in words.
 1. Two first jets side by side, with the sum of products as cost, meet K3's checklist, and K3's quarter turn
    on four coordinates is Paper 10's quarter turn on each first jet.
 2. On any space meeting the checklist, the held states are exactly pairs of Paper 10's first-jet classes:
    there is a one-to-one correspondence that sends the classes of two curves to the held state whose values
    and rates are the two curves' values and slopes at nought.
 3. On any such space, Paper 10's quarter turn applied to each first jet is the carrier's common quarter turn.
 4. Paper 10's minimum, on the carrier: for each component, every reading by one number, r times the value
    plus s times the rate, misses some held state of that component alone that is not nought.
 5. Paper 10's minimum itself, restated: no linear reading of a first jet by one number is one-to-one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper10_FirstJetGeometryOfPaper10WithItsAffineCurveMadePublic
import Theorems.Thm_APFPaper10_Paper_10s_first_jet_geometry_carried_into_the_tree_first_jets_realize_the_quotient_the_carrier_has_rank_two_and_the_quarter_turn_done_twice_is_the_reverse
import Definitions.Def_APFPaper5_K3_CarrierFrame
import Theorems.Thm_APFPaper5_K3_carrier_representation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFPaper10.ToK3

open APFPaper5.K1 APFPaper5.K3 APFPaper10.FirstJetGeometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- 1. Two first jets side by side meet K3's checklist, and K3's quarter turn is Paper 10's on each. -/
theorem two_first_jets_side_by_side_meet_the_checklist :
    IsTwoComponentCarrier coordCross coordQuarter (1, 0, 0, 0) (0, 0, 1, 0) ∧
    ∀ z w : ℝ × ℝ, coordQuarter (z.1, z.2, w.1, w.2) =
      ((quarterTurn z).1, (quarterTurn z).2, (quarterTurn w).1, (quarterTurn w).2) := by
  refine ⟨coordinate_space_is_carrier, ?_⟩
  intro z w
  simp [coordQuarter, quarterTurn]

/-- 2. On any space meeting the checklist, the held states are exactly pairs of first-jet classes. -/
theorem on_any_carrier_the_held_states_are_pairs_of_first_jet_classes (B : V → V → ℝ) (J : V → V) (a b : V)
    (hc : IsTwoComponentCarrier B J a b) :
    ∃ e : Quotient jetSetoid × Quotient jetSetoid ≃ V, ∀ f g : Curve,
      e (Quotient.mk jetSetoid f, Quotient.mk jetSetoid g) =
        frameMap J a b ⟨(firstJet f.val).1, (firstJet f.val).2, (firstJet g.val).1, (firstJet g.val).2⟩ := by
  obtain ⟨e1, he1⟩ := first_jet_quotient_realization
  refine ⟨{ toFun := fun p => frameMap J a b ⟨(e1 p.1).1, (e1 p.1).2, (e1 p.2).1, (e1 p.2).2⟩,
            invFun := fun v => (e1.symm ((frameCoords B J a b v).a1, (frameCoords B J a b v).a2),
              e1.symm ((frameCoords B J a b v).b1, (frameCoords B J a b v).b2)),
            left_inv := ?_, right_inv := ?_ }, ?_⟩
  · intro p
    simp only [frameCoords_frameMap B J a b hc, Prod.mk.eta, Equiv.symm_apply_apply]
  · intro v
    simp only [Equiv.apply_symm_apply]
    exact frameMap_frameCoords B J a b hc v
  · intro f g
    simp only [Equiv.coe_fn_mk, he1]

/-- 3. Paper 10's quarter turn on each first jet is the carrier's common quarter turn. -/
theorem Paper_10s_quarter_turn_on_each_first_jet_is_the_common_quarter_turn (B : V → V → ℝ) (J : V → V)
    (a b : V) (hc : IsTwoComponentCarrier B J a b) (z w : ℝ × ℝ) :
    frameMap J a b ⟨(quarterTurn z).1, (quarterTurn z).2, (quarterTurn w).1, (quarterTurn w).2⟩ =
      J (frameMap J a b ⟨z.1, z.2, w.1, w.2⟩) := by
  rw [← frameMap_quarter B J a b hc]
  congr 1
  apply Held2.ext <;> simp [commonTurn, quarterTurn]

/-- 4. On the carrier, every reading of one component by one number misses some held state of that
component alone that is not nought. -/
theorem no_reading_by_one_number_tells_apart_the_states_of_one_component (B : V → V → ℝ) (J : V → V)
    (a b : V) (hc : IsTwoComponentCarrier B J a b) (r s : ℝ) :
    (∃ v : V, v ≠ 0 ∧ B b v = 0 ∧ B (J b) v = 0 ∧ r * B a v + s * B (J a) v = 0) ∧
    (∃ v : V, v ≠ 0 ∧ B a v = 0 ∧ B (J a) v = 0 ∧ r * B b v + s * B (J b) v = 0) := by
  have hB0 : ∀ p : V, B p 0 = 0 := fun p => by
    have e := hc.1.2.2.2 0 p 0
    simpa using e
  obtain ⟨z, hz, hzr⟩ := rank_one_reading_has_kernel r s
  have hread : r * z.1 + s * z.2 = 0 := by
    simpa [linearReading] using hzr
  have hcoordsA := frameCoords_frameMap B J a b hc ⟨z.1, z.2, 0, 0⟩
  have hcoordsB := frameCoords_frameMap B J a b hc ⟨0, 0, z.1, z.2⟩
  simp only [frameCoords, Held2.mk.injEq] at hcoordsA hcoordsB
  refine ⟨⟨frameMap J a b ⟨z.1, z.2, 0, 0⟩, ?_, hcoordsA.2.2.1, hcoordsA.2.2.2, ?_⟩,
    ⟨frameMap J a b ⟨0, 0, z.1, z.2⟩, ?_, hcoordsB.1, hcoordsB.2.1, ?_⟩⟩
  · intro h0
    apply hz
    rw [h0, hB0, hB0] at hcoordsA
    exact Prod.ext hcoordsA.1.symm hcoordsA.2.1.symm
  · rw [hcoordsA.1, hcoordsA.2.1]
    exact hread
  · intro h0
    apply hz
    rw [h0, hB0, hB0, hB0, hB0] at hcoordsB
    exact Prod.ext hcoordsB.2.2.1.symm hcoordsB.2.2.2.symm
  · rw [hcoordsB.2.2.1, hcoordsB.2.2.2]
    exact hread

/-- 5. Paper 10's minimum, restated: no linear reading of a first jet by one number is one-to-one. -/
theorem Paper_10s_minimum_no_reading_by_one_number_is_one_to_one :
    ∀ f : (ℝ × ℝ) →ₗ[ℝ] ℝ, ¬ Function.Injective f :=
  minimum_complete_first_order_carrier.2.2

end APFPaper10.ToK3

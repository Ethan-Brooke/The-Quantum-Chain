/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper5_K3_the_carrier_in_whole_numbers
title: The K layer's checklist is met by four coordinates over any numbers that add and multiply, whole numbers among them; the checklist of 2026-11-13 is this one over the real numbers; and the whole-number carrier sits inside the real one with its cost, its quarter turn and its two marks kept
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper5_K3_CarrierOverNumbers; Def_APFPaper5_K3_CarrierFrame and
 Thm_APFPaper5_K3_carrier_representation (2026-11-13). The author's "Excellent. Proceed." of 2026-11-19
 19:25 HST.
consumes_inputs: none.
statement: (coordinate_space_is_carrier_over) for any numbers R that add and multiply, four coordinates
 from R, with the cross term of cost and the quarter turn, meet the checklist over R.
 (the_real_checklist_is_the_checklist_over_the_real_numbers) the checklist IsTwoComponentCarrier is the
 checklist over the real numbers, clause for clause. (the_carrier_in_whole_numbers) so four whole
 coordinates meet the checklist over the whole numbers. (the_whole_number_carrier_sits_in_the_real_one)
 read as real coordinates, whole coordinates keep their cross term of cost, their quarter turn and the
 two marks.
reading: the author's rulings of 2026-11-14 and 2026-11-18 have a continuum only through finer contexts.
 On that reading a place has the carrier in whole numbers, and the carrier in real numbers is what the
 family of finer contexts fills in. That it does fill it in is not shown here.
not_claimed: any limit. That an interface of the ledger is such a carrier. That the K layer's theorems
 stated over the real numbers all hold over the whole numbers: those that divide do not. Any declared
 input.
-/
import Definitions.Def_APFPaper5_K3_CarrierOverNumbers
import Theorems.Thm_APFPaper5_K3_carrier_representation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.K3

theorem coordinate_space_is_carrier_over (R : Type*) [CommRing R] :
    IsTwoComponentCarrierOver R (coordCrossOver (R := R)) (coordQuarterOver (R := R))
      (1, 0, 0, 0) (0, 0, 1, 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e e' p
    simp only [coordCrossOver, Prod.fst_add, Prod.snd_add]
    ring
  · intro r e p
    simp only [coordCrossOver, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro e p p'
    simp only [coordCrossOver, Prod.fst_add, Prod.snd_add]
    ring
  · intro r e p
    simp only [coordCrossOver, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro x y
    simp only [coordCrossOver]
    ring
  · intro x y
    simp only [coordQuarterOver, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
  · intro r x
    simp only [coordQuarterOver, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, mul_neg]
  · intro x
    simp only [coordQuarterOver]
    rfl
  · intro x y
    simp only [coordCrossOver, coordQuarterOver]
    ring
  · simp [coordCrossOver]
  · simp [coordCrossOver]
  · simp [coordCrossOver]
  · simp [coordCrossOver, coordQuarterOver]
  · intro v
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, ?_⟩
    simp [coordQuarterOver]

theorem the_real_checklist_is_the_checklist_over_the_real_numbers {W : Type*} [AddCommGroup W]
    [Module ℝ W] (B : W → W → ℝ) (J : W → W) (a b : W) :
    IsTwoComponentCarrier B J a b ↔ IsTwoComponentCarrierOver ℝ B J a b :=
  Iff.rfl

theorem the_carrier_in_whole_numbers :
    IsTwoComponentCarrierOver ℤ (coordCrossOver (R := ℤ)) (coordQuarterOver (R := ℤ))
      (1, 0, 0, 0) (0, 0, 1, 0) :=
  coordinate_space_is_carrier_over ℤ

theorem the_whole_number_carrier_sits_in_the_real_one (x y : ℤ × ℤ × ℤ × ℤ) :
    coordCross (castCoords x) (castCoords y) = ((coordCrossOver x y : ℤ) : ℝ) ∧
      coordQuarter (castCoords x) = castCoords (coordQuarterOver x) ∧
      castCoords (1, 0, 0, 0) = (1, 0, 0, 0) ∧ castCoords (0, 0, 1, 0) = (0, 0, 1, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coordCross, coordCrossOver, castCoords]
    push_cast
    ring
  · simp [coordQuarter, coordQuarterOver, castCoords]
  · simp [castCoords]
  · simp [castCoords]

end APFPaper5.K3
